import Mathlib

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    let isProgression : Set (ZMod p) → Prop := fun A =>
      ∃ (a d : ZMod p) (k : ℕ), 0 < k ∧
        A = Set.range (fun i : Fin k => a + i.val • d)
    let isSemiProgression : Set (ZMod p) → Prop := fun A =>
      ∃ x ∈ A, isProgression (A \ {x})
    let isPaving : Matroid (ZMod p) → Prop := fun K =>
      ∀ X ⊆ K.E, X.encard + 1 = K.eRank → K.Indep X
    ∀ (n : ℕ) (M N : Matroid (ZMod p)),
      0 < n → M.Finite → N.Finite → M.Loopless → N.Loopless →
      M.eRank = n → N.eRank = n →
      (isPaving N ∧ isPaving N✶) →
      ((M.E.ncard + 1 = N.E.ncard ∧ isProgression M.E) ∨
        (M.E.ncard = N.E.ncard ∧ (isProgression M.E ∨ isSemiProgression M.E))) →
      (0 : ZMod p) ∉ N.E →
      ∀ a : Fin n → ZMod p, Function.Injective a → M.IsBase (Set.range a) →
        ∃ b : Fin n → ZMod p, Function.Injective b ∧
          N.IsBase (Set.range b) ∧ ∀ i, a i + b i ∉ M.E
