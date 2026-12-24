module

public import DartLean.Slop.RingTheorems.T_102288.Basic
public import DartLean.Slop.Radicals.MaximalLeftIdeals

/-! # Prime fibers of a left distributive ring

When the Jacobson radical is nil, its saturation at a maximal left ideal is
the least completely prime two-sided ideal between the radical and that
maximal ideal. Finite covers of maximal-ideal hulls give separation of the
resulting fibers by a single ring element.
-/

@[expose] public section

namespace DartLean.DistributiveTNilpotent

open DistributiveArmendariz DistributiveSemiNoetherian

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R

private theorem jacobson_eq_cpIntersection (hd : P_104.left R) (hT : P_97.left R) :
    J = cpIntersection R := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := hT (fun _ => x) (fun _ => hx)
    have hpow : x ^ (n + 1) = 0 := by simpa [pow_succ'] using hn
    exact mem_cpIntersection.mpr fun Q _ hQ =>
      hQ.mem_of_pow_mem (n + 1) (hpow ▸ Q.zero_mem)
  · rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun M hM => cpIntersection_le_maximal (satData hd hM) hM

/-- Saturation of the Jacobson radical at a maximal left ideal stays inside it. -/
theorem radicalSat_le_maxLeft (hd : P_104.left R) (M : MaxLeft R) :
    radicalSat hd M ≤ M.val := by
  let : M.val.IsMaximal := M.property
  exact saturate_le_maximal (satData hd M.property) (Ring.jacobson_le_of_isMaximal M.val)

/-- The Jacobson radical lies in each of its saturations. -/
theorem jacobson_le_radicalSat (hd : P_104.left R) (M : MaxLeft R) :
    J ≤ radicalSat hd M :=
  le_saturate (satData hd M.property) J

/-- The radical saturation lies below every completely prime ideal between the radical
and the given maximal left ideal. -/
theorem radicalSat_le_of_isPrime (hd : P_104.left R) (M : MaxLeft R)
    {Q : Ideal R} (hQ : Q.IsPrime) (hJQ : J ≤ Q) (hQM : Q ≤ M.val) :
    radicalSat hd M ≤ Q := by
  rintro x ⟨s, hs, hsx⟩
  exact (hQ.mem_or_mem (hJQ hsx)).resolve_left fun h => hs (hQM h)

/-- The radical saturation at a maximal left ideal is completely prime. -/
theorem radicalSat_isPrime (hd : P_104.left R) (hT : P_97.left R)
    (M : MaxLeft R) : (radicalSat hd M).IsPrime := by
  change (saturate (satData hd M.property) J).IsPrime
  rw [jacobson_eq_cpIntersection hd hT]
  exact isPrime_saturate_cpIntersection (satData hd M.property) M.property

/-- The radical saturation of a maximal left ideal is determined by any other radical
saturation contained in that ideal. -/
theorem radicalSat_eq_of_le_maxLeft (hd : P_104.left R) (hT : P_97.left R)
    {M N : MaxLeft R} (hle : radicalSat hd N ≤ M.val) :
    radicalSat hd M = radicalSat hd N := by
  have hMN := radicalSat_le_of_isPrime hd M (radicalSat_isPrime hd hT N)
    (jacobson_le_radicalSat hd N) hle
  exact le_antisymm hMN (radicalSat_le_of_isPrime hd N (radicalSat_isPrime hd hT M)
    (jacobson_le_radicalSat hd M) (hMN.trans (radicalSat_le_maxLeft hd N)))

private theorem sup_radicalSat_eq_top_of_ne (hd : P_104.left R) (hT : P_97.left R)
    {M N : MaxLeft R} (hne : radicalSat hd M ≠ radicalSat hd N) :
    radicalSat hd M ⊔ radicalSat hd N = ⊤ := by
  by_contra ht
  obtain ⟨K, hK, hle⟩ := Ideal.exists_le_maximal _ ht
  have hKM := radicalSat_eq_of_le_maxLeft hd hT (M := ⟨K, hK⟩) (le_sup_left.trans hle)
  have hKN := radicalSat_eq_of_le_maxLeft hd hT (M := ⟨K, hK⟩) (le_sup_right.trans hle)
  exact hne (hKM.symm.trans hKN)

private theorem list_prod_mem_of_mem {Q : Ideal R} [Q.IsTwoSided]
    {l : List R} {b : R} (hb : b ∈ Q) (hl : b ∈ l) : l.prod ∈ Q := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Q.mul_mem_right _ hb
    · exact Q.mul_mem_left _ (ih hl)

/-- The ideal cutting out the maximal left ideals whose radical saturation agrees with
that of a maximal left ideal above C. -/
def fiberHullIdeal (hd : P_104.left R) (C : Ideal R) : Ideal R :=
  ⨅ M : {M : MaxLeft R // ∃ N : MaxLeft R,
    C ≤ N.val ∧ radicalSat hd M = radicalSat hd N}, M.val.val

/-- A maximal left ideal outside the fiber image of the hull of C can be separated
from that image by a single element. -/
theorem exists_separator_of_not_in_fiber (hd : P_104.left R) (hT : P_97.left R)
    {C : Ideal R} {M : MaxLeft R}
    (hout : ¬ ∃ N : MaxLeft R, C ≤ N.val ∧ radicalSat hd M = radicalSat hd N) :
    ∃ t : R, 1 - t ∈ radicalSat hd M ∧
      ∀ N : MaxLeft R, C ≤ N.val → t ∈ radicalSat hd N := by
  classical
  let OverC := {N : MaxLeft R // C ≤ N.val}
  have localSep (N : OverC) :
      ∃ b s : R, 1 - b ∈ radicalSat hd M ∧ s ∉ N.val.val ∧ s * b ∈ J := by
    have hsup := sup_radicalSat_eq_top_of_ne hd hT (M := M) (N := N.val)
      (fun he => hout ⟨N.val, N.property, he⟩)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (hsup ▸ Submodule.mem_top : (1 : R) ∈ radicalSat hd M ⊔ radicalSat hd N.val)
    obtain ⟨s, hs, hsb⟩ := hb
    exact ⟨b, s, by simpa [← hab] using ha, hs, hsb⟩
  choose b s hcong hnotMem hmem using localSep
  obtain ⟨F, hF⟩ := exists_finset_cover_maximal C s fun N hN =>
    ⟨⟨N, hN⟩, hnotMem ⟨N, hN⟩⟩
  let l := F.toList.map b
  let Q := radicalSat hd M
  let q := Ideal.Quotient.mk Q
  have hqb (N : OverC) : q (b N) = 1 := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr (hcong N)
    change q (1 - b N) = 0 at h
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h.symm
  have hql : q l.prod = 1 := by
    simp [l, map_list_prod, List.map_map, Function.comp_def, hqb]
  refine ⟨l.prod, (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mp ?_, ?_⟩
  · change q (1 - l.prod) = 0
    rw [map_sub, map_one, hql, sub_self]
  · intro N hN
    obtain ⟨K, hKF, hsK⟩ := hF N hN
    have hbKN : b K ∈ radicalSat hd N := ⟨s K, hsK, hmem K⟩
    exact list_prod_mem_of_mem hbKN (List.mem_map.mpr ⟨K, by simpa using hKF, rfl⟩)

/-- An ideal hull realizes the fiber image of the maximal left ideals containing C. -/
theorem fiberHullIdeal_le_iff (hd : P_104.left R) (hT : P_97.left R)
    (C : Ideal R) (M : MaxLeft R) :
    fiberHullIdeal hd C ≤ M.val ↔
      ∃ N : MaxLeft R, C ≤ N.val ∧ radicalSat hd M = radicalSat hd N := by
  constructor
  · intro hle
    by_contra hout
    obtain ⟨t, ⟨s, hs, hst⟩, ht⟩ := exists_separator_of_not_in_fiber hd hT hout
    apply hs (hle ?_)
    rw [fiberHullIdeal, Submodule.mem_iInf]
    intro K
    obtain ⟨N, hN, heq⟩ := K.property
    have htSat : t ∈ radicalSat hd K.val := by
      rw [heq]
      exact ht N hN
    have htK := radicalSat_le_maxLeft hd K.val htSat
    let : K.val.val.IsMaximal := K.val.property
    have hstK := K.val.val.add_mem (Ring.jacobson_le_of_isMaximal K.val.val hst)
      (K.val.val.mul_mem_left s htK)
    simpa [mul_sub] using hstK
  · intro h x hx
    rw [fiberHullIdeal, Submodule.mem_iInf] at hx
    exact hx ⟨M, h⟩

end DartLean.DistributiveTNilpotent
