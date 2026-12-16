import Mathlib.Combinatorics.Matroid.Rank.ENat

noncomputable def side382 {n d : ℕ} (a : Fin n → Fin d) : Matroid (Fin n) :=
  (Matroid.freeOn Set.univ).comap a

noncomputable def cost382 {n l r : ℕ} (a : Fin n → Fin l) (b : Fin n → Fin r) (U : Set (Fin n)) : ℕ :=
  ((side382 a).eRk U).toNat + ((side382 b).eRk Uᶜ).toNat

def cover382 {n l r : ℕ} (a : Fin n → Fin l) (b : Fin n → Fin r)
    (L : Set (Fin l)) (R : Set (Fin r)) : Prop :=
  ∀ x, a x ∈ L ∨ b x ∈ R

def wishpool_target_prop : Prop :=
  ∀ (n l r : ℕ) (a : Fin n → Fin l) (b : Fin n → Fin r),
    Function.Injective (fun x => (a x, b x)) →
    (∀ S, ((side382 a).eRk S).toNat = (a '' S).ncard ∧
      ((side382 b).eRk S).toNat = (b '' S).ncard ∧
      ((side382 a).Indep S ↔ Set.InjOn a S) ∧ ((side382 b).Indep S ↔ Set.InjOn b S) ∧
      ((side382 a).Indep S ∧ (side382 b).Indep S ↔
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a x ≠ a y ∧ b x ≠ b y)) ∧
    (∀ U, cover382 a b (a '' U) (b '' Uᶜ) ∧
      cost382 a b U = (a '' U).ncard + (b '' Uᶜ).ncard) ∧
    (∀ L R, cover382 a b L R → ∃ U, cost382 a b U ≤ L.ncard + R.ncard)