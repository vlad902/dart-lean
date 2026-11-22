module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingTheorems.T_309
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100380` — normal with ACC on annihilators ⟹ Baer

**Citation:** none (`citation: []`); no published statement was identified.

**Strengthening.**  The entry assumes ACC on annihilators on both sides; since `normal` forces
commutativity the theorem takes it on the left *or* on the right (equivalent, here).  The proof
uses only that every localization at a maximal ideal is a domain (not integral closedness), and
it avoids the minimal-prime / Chinese-remainder route of the informal sketch.

Proof (commutative `R`, `l(X)` the annihilator).
1. ACC on annihilators gives, for every `X`, a finite `G ⊆ X` with `l(G) = l(X)`
   (`exists_finset_leftAnnihilator_eq`: take `G` with `l(l(G))` maximal; `l l l = l`).
2. Let `A = l(X)`, `B = l(A)`.  `A ⊓ B = 0` since `R` is reduced (`T_309`).
3. `A ⊔ B = R`: otherwise both lie in a maximal ideal `m`.  Write `A = l(G)` and `B = l(F)`, with
   `G ⊆ X` and `F ⊆ A` finite.  If every `g ∈ G` dies in `R_m` (`s g = 0` for some `s ∉ m`), a
   product of the `s`'s lies in `l(G) = A ⊆ m`, absurd.  Otherwise some `g ∈ G` survives in the
   domain `R_m`; every `y ∈ F` has `y g = 0`, so `y` dies in `R_m`, and a product of the witnesses
   lies in `l(F) = B ⊆ m`, absurd.
So `R = A ⊕ B` and `A` is a direct summand. -/

namespace NormalACCBaer

variable {R : Type u} [CommRing R]

/-- With ACC on annihilators, every annihilator `l(X)` is the annihilator of a finite subset of
`X`. -/
theorem exists_finset_leftAnnihilator_eq (hwf : WellFoundedGT (LeftAnnihilatorPoset R))
    (X : Set R) :
    ∃ G : Finset R, (G : Set R) ⊆ X ∧ leftAnnihilator (G : Set R) = leftAnnihilator X := by
  classical
  let f : Finset R → LeftAnnihilatorPoset R := fun G =>
    ⟨leftAnnihilator (leftAnnihilator (G : Set R) : Set R), _, rfl⟩
  have hf : ∀ {G H : Finset R}, G ⊆ H → f G ≤ f H := fun hGH =>
    leftAnnihilator_antitone (leftAnnihilator_antitone (Finset.coe_subset.mpr hGH))
  obtain ⟨_, ⟨G, hGX, rfl⟩, hmax⟩ := wellFounded_gt.has_min (f '' {G | (G : Set R) ⊆ X})
    ⟨f ∅, ∅, by simp, rfl⟩
  refine ⟨G, hGX, le_antisymm ?_ (leftAnnihilator_antitone hGX)⟩
  intro r hr
  simp only [mem_leftAnnihilator]
  intro x hx
  have hins : (↑(insert x G) : Set R) ⊆ X := by
    rw [Finset.coe_insert]; exact Set.insert_subset hx hGX
  have heq : f G = f (insert x G) :=
    eq_of_le_of_not_lt (hf (Finset.subset_insert x G)) (hmax _ ⟨_, hins, rfl⟩)
  have heq' : leftAnnihilator (G : Set R) = leftAnnihilator (↑(insert x G) : Set R) := by
    rw [← DartLean.CoherentRules.leftAnnihilator_leftAnnihilator_leftAnnihilator (G : Set R), ← DartLean.CoherentRules.leftAnnihilator_leftAnnihilator_leftAnnihilator (↑(insert x G) : Set R)]
    exact congrArg (fun J : LeftAnnihilatorPoset R => leftAnnihilator (J.val : Set R)) heq
  rw [heq'] at hr
  exact (mem_leftAnnihilator.mp hr) x (by simp)

/-- In a commutative ring whose localization at the prime `m` is a domain, `x y = 0` forces `x` or
`y` to be killed by an element outside `m`. -/
theorem exists_notMem_mul_eq_zero {m : Ideal R} [m.IsPrime]
    (hd : IsDomain (Localization.AtPrime m)) {x y : R} (hxy : x * y = 0) :
    (∃ s ∉ m, s * x = 0) ∨ ∃ s ∉ m, s * y = 0 := by
  have h0 : algebraMap R (Localization.AtPrime m) x * algebraMap R (Localization.AtPrime m) y =
      0 := by rw [← map_mul, hxy, map_zero]
  rcases mul_eq_zero.mp h0 with h | h
  · obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).mp h
    exact Or.inl ⟨s, hs, hsx⟩
  · obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ y).mp h
    exact Or.inr ⟨s, hs, hsy⟩

/-- If each element of a finite set is killed by something outside the prime `m`, a single
element outside `m` kills them all. -/
theorem exists_notMem_forall_mul_eq_zero {m : Ideal R} (hm : m.IsPrime) (G : Finset R)
    (h : ∀ g ∈ G, ∃ s ∉ m, s * g = 0) : ∃ s ∉ m, ∀ g ∈ G, s * g = 0 := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, fun h1 => hm.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
  | insert a G _ ih =>
    obtain ⟨s, hs, hsa⟩ := h a (Finset.mem_insert_self a G)
    obtain ⟨t, ht, htG⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
    refine ⟨s * t, fun hst => (hm.mem_or_mem hst).elim hs ht, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [mul_right_comm, hsa, zero_mul]
    · rw [mul_assoc, htG g hg, mul_zero]

/-- **Core of T_100380**: in a reduced commutative ring with ACC on annihilators all of whose
localizations at maximal ideals are domains, `l(X)` and `l(l(X))` are complementary. -/
theorem isCompl_leftAnnihilator
    (hn : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hred : IsReduced R) (hwf : WellFoundedGT (LeftAnnihilatorPoset R)) (X : Set R) :
    IsCompl (leftAnnihilator X) (leftAnnihilator (leftAnnihilator X : Set R)) := by
  obtain ⟨G, hGX, hG⟩ := exists_finset_leftAnnihilator_eq hwf X
  obtain ⟨F, hFA, hF⟩ := exists_finset_leftAnnihilator_eq hwf (leftAnnihilator X : Set R)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro z hzA hzB
    have hzz : z * z = 0 := (mem_leftAnnihilator.mp hzB) z hzA
    exact hred.eq_zero z ⟨2, by rw [pow_two]; exact hzz⟩
  · rw [codisjoint_iff]
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hAm : leftAnnihilator X ≤ m := le_sup_left.trans hle
    have hBm : leftAnnihilator (F : Set R) ≤ m := hF ▸ le_sup_right.trans hle
    have hp : m.IsPrime := hm.isPrime
    by_cases hall : ∀ g ∈ G, ∃ s ∉ m, s * g = 0
    · obtain ⟨s, hs, hsG⟩ := exists_notMem_forall_mul_eq_zero hp G hall
      exact hs (hAm (hG ▸ mem_leftAnnihilator.mpr fun g hg => hsG g hg))
    · push Not at hall
      obtain ⟨g, hg, hgm⟩ := hall
      have hF' : ∀ y ∈ F, ∃ s ∉ m, s * y = 0 := fun y hy => by
        have hyg : y * g = 0 := (mem_leftAnnihilator.mp (hFA hy)) g (hGX hg)
        rcases exists_notMem_mul_eq_zero (hn m) hyg with h | ⟨s, hs, hsg⟩
        · exact h
        · exact absurd hsg (hgm s hs)
      obtain ⟨t, ht, htF⟩ := exists_notMem_forall_mul_eq_zero hp F hF'
      exact ht (hBm (mem_leftAnnihilator.mpr fun y hy => htF y hy))

end NormalACCBaer

variable {R : Type u} [Ring R]

/-- **T_100380**: a normal ring (`PROP_000118`) with ACC on annihilators (`PROP_000089`, here on the
left or on the right; the entry has both) is a Baer ring (`PROP_000007`). -/
@[dart_ring_theorem]
theorem T_100380 : P_118 R ∧ (P_89.left R ∨ P_89.right R) → P_7 R := by
  rintro ⟨h118, hacc⟩
  have hred : IsReduced R := T_309 h118
  obtain ⟨hcomm, hn⟩ := h118
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hacc' : P_89.left R :=
    hacc.elim id fun h => P_89.well_defined (RingEquiv.toOpposite R).symm h
  intro X
  exact ⟨_, NormalACCBaer.isCompl_leftAnnihilator (fun m _ => (hn m).1) hred
    (wellFoundedGT_leftAnnihilatorPoset hacc') X⟩

end DartLean
