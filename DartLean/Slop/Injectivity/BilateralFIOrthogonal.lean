module

public import DartLean.Slop.Injectivity.FIIndependentIdeals
public import DartLean.Slop.Injectivity.InjectiveEndOrthogonalLift
public import DartLean.Slop.Injectivity.FIHullMap

@[expose] public section

/-! # Orthogonal idempotents modulo the radical of a bilateral FI-injective ring

Lift the family to the endomorphism ring of an injective hull. The lifted maps
agree with maps between cyclic left ideals on essential submodules. Independence
on those submodules then gives independent cyclic ideals in the original ring.
-/

namespace DartLean.BilateralFI

open MulOpposite

universe u

variable {R P E : Type u} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup E] [Module R E]

private theorem essential_finset_coordinates (s : Finset ℕ) (D : ℕ → Submodule R P)
    (hD : ∀ i, IsEssential (D i)) :
    IsEssential (⨅ i ∈ s, (D i).comap (LinearMap.proj i : (ℕ → P) →ₗ[R] P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isEssential_top (R := R) (M := ℕ → P))
  | insert j s hj ih =>
    rw [Finset.iInf_insert]
    exact essential_inf (essential_comap _ (hD j)) ih

private theorem iSupIndep_range_of_essential (g : ℕ → P →ₗ[R] R) (ι : R →ₗ[R] E)
    (hι : Function.Injective ι) (D : ℕ → Submodule R P) (hD : ∀ i, IsEssential (D i))
    {F : ℕ → Submodule R E} (hF : iSupIndep F)
    (hmem : ∀ i x, x ∈ D i → ι (g i x) ∈ F i)
    (hker : ∀ i x, x ∈ D i → g i x = 0 → x = 0) :
    iSupIndep (fun i => LinearMap.range (g i)) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s y hy hsum j hjs
  have hex (i : ℕ) : ∃ w : P, i ∈ s → g i w = y i := by
    by_cases hi : i ∈ s
    · obtain ⟨w, hw⟩ := hy i hi
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose w hw using hex
  let z : ℕ → P := fun i => if i ∈ s then w i else 0
  have hz (i : ℕ) (hi : i ∈ s) : g i (z i) = y i := by simpa [z, hi] using hw i hi
  by_contra hyj
  have hz0 : z ≠ 0 := by
    intro he
    apply hyj
    rw [← hz j hjs, he]
    exact map_zero _
  let K := ⨅ i ∈ s, (D i).comap (LinearMap.proj i : (ℕ → P) →ₗ[R] P)
  obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn
    (isEssentialIn_top_iff.mpr (essential_finset_coordinates s D hD)) Submodule.mem_top hz0
  have hrD (i : ℕ) (hi : i ∈ s) : r • z i ∈ D i := by
    have hle : K ≤ (D i).comap (LinearMap.proj i : (ℕ → P) →ₗ[R] P) :=
      iInf₂_le i hi
    exact hle hr
  have hsum' : ∑ i ∈ s, ι (g i (r • z i)) = 0 := by
    simp only [map_smul]
    rw [← Finset.smul_sum, ← map_sum, Finset.sum_congr rfl hz, hsum, map_zero, smul_zero]
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero F).mp hF s
    (fun i => ι (g i (r • z i))) (fun i hi => hmem i _ (hrD i hi)) hsum'
  -- Injectivity of the hull map is only needed to reflect zero on the essential pieces.
  have hi0 : ∀ i ∈ s, r • z i = 0 := by
    intro i hi
    apply hker i _ (hrD i hi)
    exact hι (by simpa using hzero i hi)
  apply hr0
  funext i
  by_cases hi : i ∈ s
  · exact hi0 i hi
  · simp [z, hi]

local notation "A" => Module.End R E
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)
local notation "Q" => (R ⧸ Ring.jacobson R)ᵐᵒᵖ

/-- Bilateral FI-injectivity precludes an infinite orthogonal family of nonzero
isomorphic idempotents modulo the radical. The two displayed equations express
the maps from the first summand into all the others and their left inverses. -/
theorem no_orthogonal_family (hFI : P_108.left R) (hFIop : P_108.right R)
    {ι : R →ₗ[R] E} (hhull : IsInjectiveHull ι)
    {p : ℕ → Q} (hp : OrthogonalIdempotents p) (h0 : p 0 ≠ 0)
    (u v : ℕ → Q) (huv : ∀ i, u i * v i = p 0)
    (hvp : ∀ i, p i * v i = v i) : False := by
  classical
  let ψ := hullMap hFI hhull
  have hp' : OrthogonalIdempotents (fun i => ψ (p i)) := by
    refine ⟨fun i => (hp.idem i).map ψ, fun i j hij => ?_⟩
    change ψ (p i) * ψ (p j) = 0
    rw [← map_mul, hp.ortho hij, map_zero]
  obtain ⟨e, he, heπ⟩ := InjectiveEndQuotient.exists_orthogonal_lift hhull.injective_module hp'
  let F : ℕ → Submodule R E := fun i => LinearMap.range (e i)
  have hF0 : F 0 ≠ ⊥ := by
    intro hz
    have hz' : e 0 = 0 := LinearMap.range_eq_bot.mp hz
    apply h0
    apply hullMap_injective hFI hhull
    change ψ (p 0) = ψ 0
    rw [← heπ 0, hz', map_zero, map_zero]
  obtain ⟨_, ⟨⟨a, rfl⟩, ha⟩, ha0⟩ :=
    (Submodule.ne_bot_iff _).mp (hhull.essential_range _ hF0)
  let K : Ideal R := Submodule.span R {a}
  have haK : a ∈ K := Submodule.subset_span (by simp)
  have hefix (i : ℕ) {x : E} (hx : x ∈ F i) : e i x = x := by
    obtain ⟨y, rfl⟩ := hx
    exact congrArg (fun f : A => f y) (he.idem i).eq
  have hezero {i j : ℕ} (hij : i ≠ j) {x : E} (hx : x ∈ F j) : e i x = 0 := by
    obtain ⟨y, rfl⟩ := hx
    simpa using congrArg (fun f : A => f y) (he.ortho hij)
  have hFind : iSupIndep F := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s x hx hx0 j hj
    have hz := congrArg (e j) hx0
    rw [map_sum, map_zero, Finset.sum_eq_single j, hefix j (hx j hj)] at hz
    · exact hz
    · intro i hi hij
      exact hezero hij.symm (hx i hi)
    · exact fun hn => False.elim (hn hj)
  have hK (x : K) : ι x ∈ F 0 := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    rw [← hr, map_smul]
    exact (F 0).smul_mem _ ha
  have hlift (b : Q) : ∃ c : R, op ((Ideal.Quotient.mk (Ring.jacobson R)) c) = b := by
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (unop b)
    exact ⟨c, by simpa using congrArg op hc⟩
  choose U hU using fun i => hlift (u i)
  choose V hV using fun i => hlift (v i)
  let U' (i : ℕ) : A := extendEnd hhull (U i)
  let V' (i : ℕ) : A := extendEnd hhull (V i)
  have hUπ (i : ℕ) : π (U' i) = ψ (u i) := by
    rw [← hU i]
    exact (hullMap_mk hFI hhull _).symm
  have hVπ (i : ℕ) : π (V' i) = ψ (v i) := by
    rw [← hV i]
    exact (hullMap_mk hFI hhull _).symm
  let D (i : ℕ) : Submodule R K :=
    (LinearMap.ker (U' i * V' i - e 0) ⊓ LinearMap.ker (e i * V' i - V' i)).comap
      (ι ∘ₗ K.subtype)
  have hD (i : ℕ) : IsEssential (D i) := by
    apply essential_comap
    apply essential_inf <;> apply QCNonIBN.mem_singularIdeal.mp <;>
      apply Ideal.Quotient.eq_zero_iff_mem.mp
    · rw [map_sub, map_mul, hUπ, hVπ, heπ, ← map_mul, huv, sub_self]
    · rw [map_sub, map_mul, heπ, hVπ, ← map_mul, hvp, sub_self]
  let g (i : ℕ) : K →ₗ[R] R := (LinearMap.mulRight R (V i)) ∘ₗ K.subtype
  have hg (i : ℕ) (x : K) : V' i (ι x) = ι (g i x) := extendEnd_apply hhull _ _
  have hmem (i : ℕ) (x : K) (hx : x ∈ D i) : ι (g i x) ∈ F i := by
    have h : e i (V' i (ι x)) - V' i (ι x) = 0 := hx.2
    exact ⟨V' i (ι x), (sub_eq_zero.mp h).trans (hg i x)⟩
  have hker (i : ℕ) (x : K) (hx : x ∈ D i) (hx0 : g i x = 0) : x = 0 := by
    have h : U' i (V' i (ι x)) - e 0 (ι x) = 0 := hx.1
    rw [hg, hx0, map_zero, map_zero, hefix 0 (hK x), zero_sub, neg_eq_zero] at h
    exact Subtype.ext (hhull.injective_map (by simpa using h))
  have hind := iSupIndep_range_of_essential g ι hhull.injective_map D hD hFind hmem hker
  have hg_inj (i : ℕ) : Function.Injective (g i) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    apply hD i _ hn
    rw [eq_bot_iff]
    intro x hx
    exact hker i x hx.1 hx.2
  let I : ℕ → Ideal R := fun i => LinearMap.range (g i)
  let equiv (i : ℕ) : K ≃ₗ[R] I i := LinearEquiv.ofInjective (g i) (hg_inj i)
  apply no_repeated_cyclic hFI hFIop I hind
  · intro hz
    have hga : g 0 ⟨a, haK⟩ = 0 :=
      (Submodule.mem_bot R).mp (hz ▸ LinearMap.mem_range_self (g 0) ⟨a, haK⟩)
    have hzero := hg_inj 0 (hga.trans (map_zero (g 0)).symm)
    exact ha0 (by rw [show a = 0 from congrArg Subtype.val hzero, map_zero])
  · have hm : I 0 = Submodule.map (LinearMap.mulRight R (V 0)) K := by
      change LinearMap.range (_ ∘ₗ K.subtype) = _
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hm]
    exact (Submodule.fg_span_singleton a).map _
  · exact fun i => (equiv i).symm.trans (equiv 0)

end DartLean.BilateralFI
