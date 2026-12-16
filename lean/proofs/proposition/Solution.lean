import Target
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Data.Set.Card

theorem side382_rank {n d : ℕ} (a : Fin n → Fin d) (S : Set (Fin n)) :
    ((side382 a).eRk S).toNat = (a '' S).ncard := by
  unfold side382
  rw [Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _)]
  rfl

theorem side382_indep {n d : ℕ} (a : Fin n → Fin d) (S : Set (Fin n)) :
    (side382 a).Indep S ↔ Set.InjOn a S := by
  unfold side382
  rw [Matroid.comap_indep_iff, Matroid.freeOn_indep_iff]
  exact ⟨fun h => h.2, fun h => ⟨Set.subset_univ _, h⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n l r a b _
  refine ⟨fun S => ⟨side382_rank a S, side382_rank b S, side382_indep a S, side382_indep b S, ?_⟩,
    fun U => ⟨?_, ?_⟩, fun L R h => ⟨a ⁻¹' L, ?_⟩⟩
  · rw [side382_indep, side382_indep]
    constructor
    · rintro ⟨ha, hb⟩ x hx y hy hxy
      exact ⟨fun e => hxy (ha hx hy e), fun e => hxy (hb hx hy e)⟩
    · intro h
      refine ⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩
      · by_contra hxy
        exact (h x hx y hy hxy).1 e
      · by_contra hxy
        exact (h x hx y hy hxy).2 e
  · intro x
    by_cases hx : x ∈ U
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · unfold cost382
    rw [side382_rank, side382_rank]
  · unfold cost382
    rw [side382_rank, side382_rank]
    refine Nat.add_le_add (Set.ncard_le_ncard (Set.image_preimage_subset a L) (Set.toFinite L))
      (Set.ncard_le_ncard ?_ (Set.toFinite R))
    rintro _ ⟨x, hx, rfl⟩
    exact (h x).resolve_left hx
