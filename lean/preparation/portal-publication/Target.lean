import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

abbrev EscapeCell (n : ℕ) := Fin n × Fin n

def escapeAdjacent {n : ℕ} (p q : EscapeCell n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

def escapeEdge {n : ℕ} (p : EscapeCell n) : Prop :=
  p.1.val = 0 ∨ p.2.val = 0 ∨ p.1.val + 1 = n ∨ p.2.val + 1 = n

def escapeLegal {n : ℕ} (s : Finset (EscapeCell n)) : Prop :=
  ∀ p ∈ s, ∃ q : EscapeCell n, escapeEdge q ∧
    Relation.ReflTransGen (fun x y => escapeAdjacent x y ∧ y ∉ s) p q

def escapeMaximum (n m : ℕ) : Prop :=
  (∃ s : Finset (EscapeCell n), escapeLegal s ∧ s.card = m) ∧
    ∀ t : Finset (EscapeCell n), escapeLegal t → t.card ≤ m

abbrev EscapeVertex (n : ℕ) := EscapeCell n ⊕ Bool

def escapeGraph {n : ℕ} : EscapeVertex n → EscapeVertex n → Prop
  | .inl x, .inl y => escapeAdjacent x y
  | .inl x, .inr b => b = false ∧ escapeEdge x
  | .inr b, .inl y => b = false ∧ escapeEdge y
  | .inr a, .inr b => a ≠ b

def escapeCDS {n : ℕ} (d : Finset (EscapeVertex n)) : Prop :=
  d.Nonempty ∧
  (∀ v : EscapeVertex n, v ∉ d → ∃ u ∈ d, escapeGraph u v) ∧
  ∀ u ∈ d, ∀ v ∈ d, Relation.ReflTransGen
    (fun x y => escapeGraph x y ∧ y ∈ d) u v

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, ∃ d : Finset (EscapeVertex n),
    escapeMaximum n m ∧ escapeCDS d ∧
    (∀ e : Finset (EscapeVertex n), escapeCDS e → d.card ≤ e.card) ∧
    m + d.card = n ^ 2 + 1
