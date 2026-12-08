module

public import DartLean.Slop.RingTheorems.T_101409.DomainLayers
public import DartLean.Slop.RingTheorems.T_101409.NormalPower
public import Mathlib.Tactic.ENatToNat

@[expose] public section

namespace DartLean.CoherentPIRadical.DomainLayers

/-! # Right divisibility on the terminal nilpotent layer

Coherence controls annihilators of terminal elements. Their resulting left torsion, combined
with normal powers in the domain quotient, forces right divisibility by regular elements.
-/

open MulOpposite

universe u

variable {R : Type u} [Ring R] {P : Ideal R} [P.IsTwoSided] [IsDomain (R ⧸ P)]
variable (H : DomainLayers P)

local notation "π" => Ideal.Quotient.mk P

include H in
theorem not_fg_pow_of_ne_bot {n : ℕ} (hn : 0 < n) (hnz : P ^ n ≠ ⊥)
    (hmax : ¬ P.IsMaximal) : ¬ (P ^ n).FG := by
  intro hfg
  let I : Ideal R := P ^ n
  have : Module.Finite R I := Module.Finite.of_fg_top ((Submodule.fg_top I).mpr hfg)
  have hbot : (⊥ : Submodule R I) ≠ ⊤ := by
    intro h
    apply hnz
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : (⟨x, hx⟩ : I) ∈ (⊥ : Submodule R I) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx'
    exact congrArg Subtype.val hx'
  obtain ⟨L, hL, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R I)).resolve_left hbot
  obtain ⟨x, hx⟩ : ∃ x : I, x ∉ L := by
    by_contra! h
    exact hL.1 (eq_top_iff.mpr (fun x _ => h x))
  let V := I ⧸ L
  let : IsSimpleModule R V := isSimpleModule_iff_isCoatom.mpr hL
  let z : V := Submodule.Quotient.mk x
  have hz : z ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero L).mp h)
  let M : Ideal R := (LinearMap.toSpanSingleton R V z).ker
  have hM : M.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal R hz
  have hPM : P ≤ M := (CenterTopRegular.le_jacobson_of_forall_isNilpotent H.nil).trans (by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_le (show M ∈ {I : Ideal R | I.IsMaximal} from hM))
  let : M.IsTwoSided := by
    have hcom : (M.map π).comap π = M := by
      rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective]
      change M ⊔ RingHom.ker π = M
      rw [Ideal.mk_ker, sup_eq_left.mpr hPM]
    have hm : (M.map π).IsMaximal :=
      hM.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    refine ⟨fun {a} b ha => ?_⟩
    rw [← hcom, Ideal.mem_comap, map_mul]
    exact DistributiveQuasiDuo.P_96_left_of_P_104_left H.leftDistrib _ hm _
      (Ideal.mem_map_of_mem π ha) _
  obtain ⟨c, hcM, hcP⟩ : ∃ c ∈ M, c ∉ P := by
    by_contra! h
    exact hmax (le_antisymm hPM h ▸ hM)
  obtain ⟨v, hv, hcv⟩ := H.left_divides hcP (n - 1) (x : R)
    (by rw [Nat.sub_add_cancel hn]; exact x.property)
  have hvI : v ∈ I := by rwa [Nat.sub_add_cancel hn] at hv
  let y : V := Submodule.Quotient.mk (⟨v, hvI⟩ : I)
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective R hz y
  have hcz : c • y = 0 := by
    rw [← hb, LinearMap.toSpanSingleton_apply, ← mul_smul]
    exact LinearMap.mem_ker.mp (M.mul_mem_right b hcM)
  apply hz
  rw [← hcz]
  change (Submodule.Quotient.mk x : V) = c • Submodule.Quotient.mk (⟨v, hvI⟩ : I)
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hcv.symm)

include H in
theorem left_torsion_terminal {n : ℕ} (hn : 0 < n) (hP : P ^ (n + 1) = ⊥)
    (hnz : P ^ n ≠ ⊥) (hmax : ¬ P.IsMaximal) (p : R) (hp : p ∈ P ^ n) :
    ∃ c ∉ P, c * p = 0 := by
  by_contra! h
  have hAnn : leftAnnihilator {p} = P := by
    ext c
    rw [mem_leftAnnihilator_singleton]
    refine ⟨fun hc => by_contra fun hcP => h c hcP hc, fun hc => ?_⟩
    have : c * p ∈ P ^ (1 + n) := DartLean.PIRNilDomain.mul_mem_pow P (by simpa only [Submodule.pow_one] using hc) hp
    rw [Nat.add_comm, hP, Submodule.mem_bot] at this
    exact this
  have hfg : P.FG := hAnn ▸ H.fg_ann p
  exact H.not_fg_pow_of_ne_bot Nat.one_pos (fun h => hnz
    (le_antisymm (h ▸ Ideal.pow_le_pow_right hn) bot_le)) hmax (by rwa [Submodule.pow_one])

omit [IsDomain (R ⧸ P)] in
private theorem mul_terminal_eq_zero {n : ℕ} (hP : P ^ (n + 1) = ⊥) {x z : R}
    (hx : x ∈ P ^ n) (hz : z ∈ P) : x * z = 0 := by
  have h := DartLean.PIRNilDomain.mul_mem_pow P hx (show z ∈ P ^ 1 by simpa only [Submodule.pow_one] using hz)
  rwa [hP, Submodule.mem_bot] at h

include H in
/-- Regular elements act surjectively on the right on the terminal ideal. -/
theorem right_surjective_terminal {n : ℕ} (hn : 0 < n) (hP : P ^ (n + 1) = ⊥)
    (hnz : P ^ n ≠ ⊥) (hmax : ¬ P.IsMaximal) (s : R) (hs : s ∈ nonZeroDivisors R) (p : R) (hp : p ∈ P ^ n) :
    ∃ v ∈ P ^ n, v * s = p := by
  have hsP : s ∉ P := by
    intro h
    obtain ⟨m, hm⟩ := H.nil s h
    have hs0 : (1 : R) = 0 := by
      have hsk := (mem_nonZeroDivisors_iff.mp (pow_mem hs m)).2 1
      exact hsk (by rw [hm, mul_zero])
    exact (one_ne_zero : (1 : R ⧸ P) ≠ 0) (by simpa using congrArg π hs0)
  have hdr := PIRDistributive.P_104_right_of_surjective π Ideal.Quotient.mk_surjective H.distrib
  have hpi := P51.P_51_of_surjective π Ideal.Quotient.mk_surjective H.pi
  obtain ⟨k, hk, hnorm⟩ := exists_pow_mul_eq_preserving_right_maximal H.leftDistrib hdr hpi
    (show π s ≠ 0 from fun h => hsP (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let q := s ^ k
  have hq (a : R) : ∃ b : R, q * a - b * q ∈ P ∧
      ∀ (M : Ideal (R ⧸ P)ᵐᵒᵖ), M.IsMaximal → op (π a) ∈ M → op (π b) ∈ M := by
    obtain ⟨b, hb, hMb⟩ := hnorm (π a)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨r, Ideal.Quotient.eq_zero_iff_mem.mp ?_, by simpa only [hr] using hMb⟩
    rw [map_sub, map_mul, map_mul, hr, map_pow, hb, sub_self]
  have htransport {x a b : R} (hx : x ∈ P ^ n) (h : q * a - b * q ∈ P) :
      x * q * a = x * b * q := by
    have hzero := mul_terminal_eq_zero hP hx h
    rwa [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc] at hzero
  suffices h : ∃ v ∈ P ^ n, v * q = p by
    obtain ⟨v, hv, hvs⟩ := h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact ⟨v * s ^ m, Ideal.mul_mem_right _ _ hv, by rw [mul_assoc, ← pow_succ]; exact hvs⟩
  by_contra! h
  let K : Ideal Rᵐᵒᵖ :=
    { carrier := {a | ∃ v ∈ P ^ n, v * q = p * a.unop}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨v, hv, hva⟩ ⟨w, hw, hwb⟩
        exact ⟨v + w, add_mem hv hw, by rw [add_mul, hva, hwb, unop_add, mul_add]⟩
      smul_mem' := by
        rintro a b ⟨v, hv, hvb⟩
        obtain ⟨c, hc, -⟩ := hq a.unop
        refine ⟨v * c, Ideal.mul_mem_right _ _ hv, ?_⟩
        change v * c * q = p * (b.unop * a.unop)
        rw [← htransport hv hc, hvb, mul_assoc] }
  have hK : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ K := htop ▸ Submodule.mem_top
    obtain ⟨v, hv, hvs⟩ := h1
    exact h v hv (by simpa using hvs)
  obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal K hK
  let F : Rᵐᵒᵖ →+* (R ⧸ P)ᵐᵒᵖ := RingHom.op π
  have hF : Function.Surjective F := fun a => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective a.unop
    exact ⟨op r, congrArg op hr⟩
  have hker : RingHom.ker F ≤ M := by
    intro r hr
    have hr0 : F r = 0 := hr
    have hrP : r.unop ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop hr0)
    apply hKM
    exact ⟨0, zero_mem _, by rw [zero_mul, mul_terminal_eq_zero hP hp hrP]⟩
  have hMF : (M.map F).IsMaximal := hM.map_of_surjective_of_ker_le hF hker
  obtain ⟨c, hc, hcp⟩ := H.left_torsion_terminal hn hP hnz hmax p hp
  obtain ⟨v, hv, hcv⟩ := H.left_divides hc (n - 1) p (by rwa [Nat.sub_add_cancel hn])
  rw [Nat.sub_add_cancel hn] at hv
  obtain ⟨e, a, b, hea, heb⟩ := DartLean.PIRDistributive.exists_stephenson_right H.distrib p (v * q)
  obtain ⟨a', ha', _⟩ := hq a
  have heK : op e ∈ K := ⟨v * a', Ideal.mul_mem_right _ _ hv, by
    rw [← htransport hv ha', ← hea]; rfl⟩
  obtain ⟨d, hd, hdM⟩ := hq e
  have hx : p * q * (1 - e) = 0 := by
    rw [← hcv, mul_assoc c, mul_assoc, heb, ← mul_assoc, hcp, zero_mul]
  have hx' : p * (1 - d) * q = 0 := by
    simpa only [mul_sub, mul_one, sub_mul, one_mul, htransport hp hd] using hx
  have h1dK : op (1 - d) ∈ K := ⟨0, zero_mem _, by
    change 0 * q = p * (1 - d)
    rw [zero_mul, (mem_nonZeroDivisors_iff.mp (pow_mem hs k)).2 _ hx']⟩
  have hdF : op (π d) ∈ M.map F := hdM _ hMF (Ideal.mem_map_of_mem F (hKM heK))
  have h1dF : (1 - op (π d)) ∈ M.map F := by
    simpa only [show F (op (1 - d)) = 1 - op (π d) by simp [F]] using
      Ideal.mem_map_of_mem F (hKM h1dK)
  have h1F : (1 : (R ⧸ P)ᵐᵒᵖ) ∈ M.map F := by simpa using add_mem h1dF hdF
  exact hMF.ne_top ((Ideal.eq_top_iff_one _).mpr h1F)

end DartLean.CoherentPIRadical.DomainLayers
