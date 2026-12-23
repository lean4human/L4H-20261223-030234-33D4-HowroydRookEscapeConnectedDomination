import Target
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

open Relation Finset

def EscapePath {n : ℕ} (s : Finset (EscapeCell n)) (p q : EscapeCell n) : Prop :=
  ReflTransGen (fun x y => escapeAdjacent x y ∧ y ∉ s) p q

def ExitReach {n : ℕ} (s : Finset (EscapeCell n)) (p : EscapeCell n) : Prop :=
  ∃ q, escapeEdge q ∧ EscapePath s p q

theorem escapeAdjacent_symm {n : ℕ} {p q : EscapeCell n} (h : escapeAdjacent p q) :
    escapeAdjacent q p := by
  rcases h with ⟨h,hs⟩ | ⟨h,hs⟩
  · exact Or.inl ⟨h.symm,hs.symm⟩
  · exact Or.inr ⟨h.symm,hs.symm⟩

theorem exitReach_head {n : ℕ} {s : Finset (EscapeCell n)} {p q : EscapeCell n}
    (ha : escapeAdjacent p q) (hq : q ∉ s) (hr : ExitReach s q) : ExitReach s p := by
  obtain ⟨z,hz,hw⟩ := hr
  exact ⟨z,hz,hw.head ⟨ha,hq⟩⟩

theorem exitReach_swap {n : ℕ} {s : Finset (EscapeCell n)} {h r : EscapeCell n}
    (hbad : ¬ ExitReach s h) (p : EscapeCell n) (hp : ExitReach s p) :
    ExitReach (insert h (s.erase r)) p := by
  obtain ⟨q,hq,hw⟩ := hp
  refine ⟨q,hq,?_⟩
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head a b hstep htail ih =>
    have hb : b ≠ h := by
      intro e
      subst b
      exact hbad ⟨q,hq,htail⟩
    exact ih.head ⟨hstep.1,by simp [hb,hstep.2]⟩

theorem escape_swap_legal {n : ℕ} {s : Finset (EscapeCell n)} {h r : EscapeCell n}
    (hs : escapeLegal s) (hh : h ∉ s) (hbad : ¬ ExitReach s h)
    (hr : r ∈ s) (ha : escapeAdjacent h r) :
    escapeLegal (insert h (s.erase r)) := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · have hrnew : r ∉ insert p (s.erase r) := by
      have : r ≠ p := fun e => hh (e ▸ hr)
      simp [this]
    exact exitReach_head ha hrnew (exitReach_swap hbad r (hs r hr))
  · exact exitReach_swap hbad p (hs p (mem_erase.mp hp).2)

noncomputable def escapedHoles {n : ℕ} (s : Finset (EscapeCell n)) : Finset (EscapeCell n) := by
  classical
  exact univ.filter fun p => p ∉ s ∧ ExitReach s p

theorem mem_escapedHoles {n : ℕ} (s : Finset (EscapeCell n)) (p : EscapeCell n) :
    p ∈ escapedHoles s ↔ p ∉ s ∧ ExitReach s p := by
  classical
  simp [escapedHoles]

theorem escape_swap_improves {n : ℕ} {s : Finset (EscapeCell n)} {h r : EscapeCell n}
    (hs : escapeLegal s) (hh : h ∉ s) (hbad : ¬ ExitReach s h) (hr : r ∈ s) :
    s.card = (insert h (s.erase r)).card ∧
      (escapedHoles s).card < (escapedHoles (insert h (s.erase r))).card := by
  constructor
  · rw [card_insert_of_notMem (fun ht => hh (mem_erase.mp ht).2), card_erase_of_mem hr]
    have : 0 < s.card := card_pos.mpr ⟨r,hr⟩
    omega
  · have hinc : insert r (escapedHoles s) ⊆ escapedHoles (insert h (s.erase r)) := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · have hne : p ≠ h := fun e => hh (e ▸ hr)
        exact (mem_escapedHoles _ _).2 ⟨by simp [hne], exitReach_swap hbad p (hs p hr)⟩
      · obtain ⟨hn,hex⟩ := (mem_escapedHoles _ _).1 hp
        have hne : p ≠ h := fun e => hbad (e ▸ hex)
        exact (mem_escapedHoles _ _).2 ⟨by simp [hne,hn],exitReach_swap hbad p hex⟩
    have hnr : r ∉ escapedHoles s := fun hmem => ((mem_escapedHoles _ _).1 hmem).1 hr
    have hc := card_le_card hinc
    rw [card_insert_of_notMem hnr] at hc
    omega

theorem blocked_hole_has_rook_neighbor {n : ℕ} (s : Finset (EscapeCell n))
    (hex : ∃ p, p ∉ s ∧ ¬ ExitReach s p) :
    ∃ h r, h ∉ s ∧ ¬ ExitReach s h ∧ r ∈ s ∧ escapeAdjacent h r := by
  classical
  let bad : Finset (EscapeCell n) := univ.filter fun p => p ∉ s ∧ ¬ ExitReach s p
  obtain ⟨h,hm,hmin⟩ := exists_min_image bad (fun p => p.1.val)
    (by obtain ⟨p,hp,hb⟩ := hex; exact ⟨p,by simp [bad,hp,hb]⟩)
  have hh : h ∉ s ∧ ¬ ExitReach s h := by simpa [bad] using hm
  have hi : 0 < h.1.val := by
    by_contra! hzero
    exact hh.2 ⟨h,Or.inl (by omega),ReflTransGen.refl⟩
  let r : EscapeCell n := (⟨h.1.val-1,by have := h.1.isLt; omega⟩,h.2)
  have ha : escapeAdjacent h r := Or.inr ⟨rfl,Or.inr (by dsimp [r]; omega)⟩
  have hr : r ∈ s := by
    by_contra hn
    have hb : ¬ ExitReach s r := fun he => hh.2 (exitReach_head ha hn he)
    have hm' : r ∈ bad := by simp [bad,hn,hb]
    have hle := hmin r hm'
    dsimp [r] at hle
    omega
  exact ⟨h,r,hh.1,hh.2,hr,ha⟩

theorem escape_optimized {n : ℕ} :
    ∃ s : Finset (EscapeCell n), escapeLegal s ∧
      (∀ t : Finset (EscapeCell n), escapeLegal t → t.card ≤ s.card) ∧
      (∀ p, p ∉ s → ExitReach s p) := by
  classical
  let legal : Finset (Finset (EscapeCell n)) := univ.filter escapeLegal
  have hne : legal.Nonempty := ⟨∅,by simp [legal,escapeLegal]⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image legal Finset.card hne
  have hsleg : escapeLegal s := (mem_filter.mp hs).2
  have hmax' : ∀ t : Finset (EscapeCell n), escapeLegal t → t.card ≤ s.card := fun t ht =>
    hmax t (mem_filter.mpr ⟨mem_univ _,ht⟩)
  let opt := legal.filter fun t => t.card = s.card
  obtain ⟨t,ht,htmax⟩ := exists_max_image opt (fun u => (escapedHoles u).card)
    ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  have htleg : escapeLegal t := (mem_filter.mp (mem_filter.mp ht).1).2
  have htc : t.card = s.card := (mem_filter.mp ht).2
  refine ⟨t,htleg,fun u hu => htc ▸ hmax' u hu,?_⟩
  intro p hp
  by_contra hb
  obtain ⟨h,r,hh,hbad,hr,ha⟩ := blocked_hole_has_rook_neighbor t ⟨p,hp,hb⟩
  have hleg := escape_swap_legal htleg hh hbad hr ha
  obtain ⟨hc,hi⟩ := escape_swap_improves htleg hh hbad hr
  have hm : insert h (t.erase r) ∈ opt := by
    apply mem_filter.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,hleg⟩,hc.symm.trans htc⟩
  exact (not_lt_of_ge (htmax _ hm)) hi

open Relation Finset

def boardDom {n : ℕ} (s : Finset (EscapeCell n)) : Finset (EscapeVertex n) :=
  insert (Sum.inr false) ((univ \ s).map Function.Embedding.inl)

theorem mem_boardDom_cell {n : ℕ} (s : Finset (EscapeCell n)) (p : EscapeCell n) :
    Sum.inl p ∈ boardDom s ↔ p ∉ s := by
  simp [boardDom]

theorem mem_boardDom_out {n : ℕ} (s : Finset (EscapeCell n)) (b : Bool) :
    Sum.inr b ∈ boardDom s ↔ b = false := by
  simp [boardDom]

theorem boardDom_card {n : ℕ} (s : Finset (EscapeCell n)) :
    (boardDom s).card = n^2 - s.card + 1 := by
  unfold boardDom
  rw [card_insert_of_notMem (by simp),card_map,card_sdiff_of_subset (subset_univ s)]
  simp [pow_two]

theorem escapeGraph_symm {n : ℕ} {p q : EscapeVertex n} (h : escapeGraph p q) :
    escapeGraph q p := by
  cases p <;> cases q <;> simp_all [escapeGraph,escapeAdjacent_symm,ne_comm]

def DomPath {n : ℕ} (d : Finset (EscapeVertex n)) (p q : EscapeVertex n) : Prop :=
  ReflTransGen (fun x y => escapeGraph x y ∧ y ∈ d) p q

theorem DomPath.reverse {n : ℕ} {d : Finset (EscapeVertex n)} {p q : EscapeVertex n}
    (hp : p ∈ d) (h : DomPath d p q) : DomPath d q p := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b hab hbc ih =>
    have ha : a ∈ d := by
      rcases hab.cases_head with he | ⟨c,hc,hrest⟩
      · exact he ▸ hp
      · induction hrest with
        | refl => exact hc.2
        | tail _ hstep _ => exact hstep.2
    exact ih.head ⟨escapeGraph_symm hbc.1,ha⟩

theorem exitReach_domPath {n : ℕ} {s : Finset (EscapeCell n)} {p : EscapeCell n}
    (h : ExitReach s p) : DomPath (boardDom s) (Sum.inl p) (Sum.inr false) := by
  obtain ⟨q,hq,hw⟩ := h
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.single ⟨⟨rfl,hq⟩,(mem_boardDom_out s false).2 rfl⟩
  | @head a b hstep htail ih =>
    exact ih.head ⟨show escapeGraph (Sum.inl a) (Sum.inl b) from hstep.1,(mem_boardDom_cell s b).2 hstep.2⟩

theorem boardDom_cds {n : ℕ} {s : Finset (EscapeCell n)} (hs : escapeLegal s)
    (hall : ∀ p, p ∉ s → ExitReach s p) : escapeCDS (boardDom s) := by
  have hroot : Sum.inr false ∈ boardDom s := (mem_boardDom_out s false).2 rfl
  refine ⟨⟨_,hroot⟩,?_,?_⟩
  · intro v hv
    cases v with
    | inr b =>
      have hb : b ≠ false := fun h => hv ((mem_boardDom_out s b).2 h)
      exact ⟨Sum.inr false,hroot,show false ≠ b from Ne.symm hb⟩
    | inl p =>
      have hp : p ∈ s := by by_contra h; exact hv ((mem_boardDom_cell s p).2 h)
      obtain ⟨q,hq,hw⟩ := hs p hp
      rcases hw.cases_head with he | ⟨c,hc,hrest⟩
      · exact ⟨Sum.inr false,hroot,⟨rfl,he ▸ hq⟩⟩
      · exact ⟨Sum.inl c,(mem_boardDom_cell s c).2 hc.2,escapeAdjacent_symm hc.1⟩
  · have hpath : ∀ v ∈ boardDom s, DomPath (boardDom s) v (Sum.inr false) := by
      intro v hv
      cases v with
      | inr b =>
        have hb := (mem_boardDom_out s b).1 hv
        subst b
        exact ReflTransGen.refl
      | inl p => exact exitReach_domPath (hall p ((mem_boardDom_cell s p).1 hv))
    intro u hu v hv
    exact (hpath u hu).trans ((hpath v hv).reverse hv)

theorem cds_has_root {n : ℕ} (hn : 0 < n) {d : Finset (EscapeVertex n)}
    (hd : escapeCDS d) : Sum.inr false ∈ d := by
  by_contra hr
  have ht : Sum.inr true ∈ d := by
    by_contra h
    obtain ⟨u,hu,hg⟩ := hd.2.1 (Sum.inr true) h
    cases u with
    | inl p => exact Bool.false_ne_true hg.1.symm
    | inr b =>
      have hb : b = false := by cases b <;> simp_all
      subst b
      exact hr hu
  have hsingle : ∀ u ∈ d, u = Sum.inr true := by
    intro u hu
    have hw := hd.2.2 _ ht u hu
    rcases hw.cases_head with he | ⟨w,hw,hrest⟩
    · exact he.symm
    · exfalso
      cases w with
      | inl p => exact Bool.false_ne_true hw.1.1.symm
      | inr b =>
        have hb : b = false := by
          cases b
          · rfl
          · exact False.elim (hw.1 rfl)
        subst b
        exact hr hw.2
  let p : EscapeCell n := (⟨0,hn⟩,⟨0,hn⟩)
  have hp : Sum.inl p ∉ d := fun h => by cases hsingle _ h
  obtain ⟨z,hz,he⟩ := hd.2.1 _ hp
  rw [hsingle z hz] at he
  exact Bool.false_ne_true he.1.symm

def domRooks {n : ℕ} (d : Finset (EscapeVertex n)) : Finset (EscapeCell n) :=
  univ.filter fun p => Sum.inl p ∉ d

theorem mem_domRooks {n : ℕ} (d : Finset (EscapeVertex n)) (p : EscapeCell n) :
    p ∈ domRooks d ↔ Sum.inl p ∉ d := by simp [domRooks]

theorem domPath_exitReach {n : ℕ} {d : Finset (EscapeVertex n)} {v : EscapeVertex n}
    (h : DomPath d v (Sum.inr false)) :
    ∀ p, v = Sum.inl p → ExitReach (domRooks d) p := by
  induction h using ReflTransGen.head_induction_on with
  | refl => intro p hp; cases hp
  | @head a b hab htail ih =>
    intro p hp
    subst a
    cases b with
    | inl q =>
      exact exitReach_head hab.1 (by simpa [mem_domRooks] using hab.2) (ih q rfl)
    | inr b => exact ⟨p,hab.1.2,ReflTransGen.refl⟩

theorem domRooks_legal {n : ℕ} (hn : 0 < n) {d : Finset (EscapeVertex n)}
    (hd : escapeCDS d) : escapeLegal (domRooks d) := by
  intro p hp
  have hroot := cds_has_root hn hd
  obtain ⟨v,hv,ha⟩ := hd.2.1 (Sum.inl p) ((mem_domRooks d p).1 hp)
  cases v with
  | inl q =>
    exact exitReach_head (escapeAdjacent_symm ha) (by simpa [mem_domRooks] using hv)
      (domPath_exitReach (hd.2.2 _ hv _ hroot) q rfl)
  | inr b => exact ⟨p,ha.2,ReflTransGen.refl⟩

theorem domRooks_card_bound {n : ℕ} {d : Finset (EscapeVertex n)}
    (hr : Sum.inr false ∈ d) : n^2 + 1 ≤ (domRooks d).card + d.card := by
  have hsub : boardDom (domRooks d) ⊆ d := by
    intro x hx
    cases x with
    | inl p => simpa [mem_boardDom_cell,mem_domRooks] using hx
    | inr b =>
      have he := (mem_boardDom_out _ b).1 hx
      subst b
      exact hr
  have hl := card_le_card hsub
  rw [boardDom_card] at hl
  omega

theorem rook_domination_identity {n : ℕ} (hn : 0 < n) : ∃ m : ℕ, ∃ d : Finset (EscapeVertex n),
    escapeMaximum n m ∧ escapeCDS d ∧
    (∀ e : Finset (EscapeVertex n), escapeCDS e → d.card ≤ e.card) ∧ m + d.card = n ^ 2 + 1 := by
  obtain ⟨s,hs,hm,hall⟩ := escape_optimized (n := n)
  have hsle : s.card ≤ n^2 := by
    simpa [pow_two] using (card_le_card (subset_univ s))
  refine ⟨s.card,boardDom s,⟨⟨s,hs,rfl⟩,hm⟩,boardDom_cds hs hall,?_,?_⟩
  · intro e he
    have hh := domRooks_card_bound (cds_has_root hn he)
    have hc := hm _ (domRooks_legal hn he)
    rw [boardDom_card]
    omega
  · rw [boardDom_card]
    omega
theorem wishpool_solution : wishpool_target_prop :=
  fun n hn => rook_domination_identity (n := n) hn
