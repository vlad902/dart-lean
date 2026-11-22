module

public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

namespace DartLean

/-! # Uniform dimension of a product of two left-uniform rings is `2`

If `A` and `B` are left uniform (`A` as a module over itself has `udim = 1`), then
`A × B = ker(snd) ⊕ ker(fst)` is a direct sum of two uniform left ideals, essential (it is
everything), so `udim (A × B) (A × B) = 2`. -/

namespace ProdUniform

variable {A B : Type*} [Ring A] [Ring B]

/-- `ker snd = A × 0` is a uniform left ideal of `A × B` when `A` is uniform. -/
theorem isUniform_ker_snd (hA : IsUniformSubmodule (⊤ : Submodule A A)) :
    IsUniformSubmodule (RingHom.ker (RingHom.snd A B)) := by
  refine ⟨?_, fun K L hK hL hK0 hL0 => ?_⟩
  · intro h
    have : ((1 : A), (0 : B)) ∈ RingHom.ker (RingHom.snd A B) := by simp [RingHom.mem_ker]
    rw [h] at this
    have h1 : ((1 : A), (0 : B)) = 0 := this
    obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).mp hA.1
    apply hx
    have h1' : (1 : A) = 0 := congrArg Prod.fst h1
    rw [← mul_one x, h1', mul_zero]
  · have key : ∀ M : Ideal (A × B), M ≤ RingHom.ker (RingHom.snd A B) → M ≠ ⊥ →
        Ideal.map (RingHom.fst A B) M ≠ ⊥ := by
      intro M hM hM0 h
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
      have h2 : z.2 = 0 := hM hz
      have h1 : z.1 = 0 := by
        have : (RingHom.fst A B) z ∈ Ideal.map (RingHom.fst A B) M := Ideal.mem_map_of_mem _ hz
        rw [h] at this
        exact this
      exact hz0 (Prod.ext h1 h2)
    have hK' := key K hK hK0
    have hL' := key L hL hL0
    have hne := hA.2 (Ideal.map (RingHom.fst A B) K) (Ideal.map (RingHom.fst A B) L) le_top le_top
      hK' hL'
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Submodule.mem_inf] at ha
    obtain ⟨z, hz, hza⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.fst A B)
      Prod.fst_surjective).mp ha.1
    obtain ⟨w, hw, hwa⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.fst A B)
      Prod.fst_surjective).mp ha.2
    have hzw : z = w := Prod.ext (hza.trans hwa.symm) ((hK hz).trans (hL hw).symm)
    intro hbot
    have : z ∈ K ⊓ L := ⟨hz, hzw ▸ hw⟩
    rw [hbot] at this
    have hz0 : z = 0 := this
    exact ha0 (hza ▸ congrArg Prod.fst hz0)

/-- `ker fst = A × 0` is a uniform left ideal of `A × B` when `A` is uniform. -/
theorem isUniform_ker_fst (hB : IsUniformSubmodule (⊤ : Submodule B B)) :
    IsUniformSubmodule (RingHom.ker (RingHom.fst A B)) := by
  refine ⟨?_, fun K L hK hL hK0 hL0 => ?_⟩
  · intro h
    have : ((0 : A), (1 : B)) ∈ RingHom.ker (RingHom.fst A B) := by simp [RingHom.mem_ker]
    rw [h] at this
    have h1 : ((0 : A), (1 : B)) = 0 := this
    obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).mp hB.1
    apply hx
    have h1' : (1 : B) = 0 := congrArg Prod.snd h1
    rw [← mul_one x, h1', mul_zero]
  · have key : ∀ M : Ideal (A × B), M ≤ RingHom.ker (RingHom.fst A B) → M ≠ ⊥ →
        Ideal.map (RingHom.snd A B) M ≠ ⊥ := by
      intro M hM hM0 h
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
      have h1 : z.1 = 0 := hM hz
      have h2 : z.2 = 0 := by
        have : (RingHom.snd A B) z ∈ Ideal.map (RingHom.snd A B) M := Ideal.mem_map_of_mem _ hz
        rw [h] at this
        exact this
      exact hz0 (Prod.ext h1 h2)
    have hK' := key K hK hK0
    have hL' := key L hL hL0
    have hne := hB.2 (Ideal.map (RingHom.snd A B) K) (Ideal.map (RingHom.snd A B) L) le_top le_top
      hK' hL'
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Submodule.mem_inf] at ha
    obtain ⟨z, hz, hza⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.snd A B)
      Prod.snd_surjective).mp ha.1
    obtain ⟨w, hw, hwa⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.snd A B)
      Prod.snd_surjective).mp ha.2
    have hzw : z = w := Prod.ext ((hK hz).trans (hL hw).symm) (hza.trans hwa.symm)
    intro hbot
    have : z ∈ K ⊓ L := ⟨hz, hzw ▸ hw⟩
    rw [hbot] at this
    have hz0 : z = 0 := this
    exact ha0 (hza ▸ congrArg Prod.snd hz0)


theorem isUniformSum_two_top (hA : IsUniformSubmodule (⊤ : Submodule A A))
    (hB : IsUniformSubmodule (⊤ : Submodule B B)) :
    IsUniformSum 2 (⊤ : Submodule (A × B) (A × B)) := by
  refine ⟨RingHom.ker (RingHom.snd A B), RingHom.ker (RingHom.fst A B),
    isUniform_ker_snd hA, ⟨RingHom.ker (RingHom.fst A B), ⊥, isUniform_ker_fst hB, rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact disjoint_bot_right
  · simp
  · rw [Submodule.disjoint_def]
    intro z h1 h2
    exact Prod.ext h2 h1
  · refine (eq_top_iff.mpr fun z _ => ?_).symm
    have : z = (z.1, 0) + (0, z.2) := by simp
    rw [this]
    exact Submodule.add_mem_sup (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker])

/-- `udim (A × B) (A × B) = 2` for left-uniform `A`, `B`. -/
theorem udim_prod_eq_two (hA : IsUniformSubmodule (⊤ : Submodule A A))
    (hB : IsUniformSubmodule (⊤ : Submodule B B)) :
    udim (A × B) (A × B) = 2 :=
  udim_eq_of_isUniformSum (isUniformSum_two_top hA hB) isEssential_top

/-- A commutative domain is uniform as a module over itself. -/
theorem isUniform_top_of_isDomain (A : Type*) [CommRing A] [IsDomain A] :
    IsUniformSubmodule (⊤ : Submodule A A) := by
  refine ⟨top_ne_bot, fun K L _ _ hK hL => ?_⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  intro h
  have hab : a * b ∈ K ⊓ L :=
    ⟨by rw [mul_comm]; exact K.smul_mem b ha, L.smul_mem a hb⟩
  rw [h] at hab
  exact mul_ne_zero ha0 hb0 hab

end ProdUniform

end DartLean
