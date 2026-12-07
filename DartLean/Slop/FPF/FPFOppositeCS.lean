module

public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.FPF.FPFKaschHelpers

@[expose] public section

/-! # Trace obstruction to proper infiniteness in an opposite CS ring -/

namespace DartLean.FPFOppositeCS

open MulOpposite

universe u v
variable {R : Type u} [Ring R]

private theorem idem_op {x : R} (h : IsIdempotentElem x) : IsIdempotentElem (op x) :=
  congrArg op h.eq

private theorem span_fix {e x : R} (he : IsIdempotentElem e) (hx : x ∈ Ideal.span {e}) :
    x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx

private theorem span_mono_of_fix {e f : R} (hf : IsIdempotentElem f)
    (hef : e * f = e) : (Ideal.span {e} : Ideal R) ≤ Ideal.span {f} :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr hef))

private theorem exists_relative_closure (hcs : IsCSRing R) {g : R}
    (hg : IsIdempotentElem g) {N : Ideal R} (hN : N ≤ Ideal.span {g}) :
    ∃ q, IsIdempotentElem q ∧ q * g = q ∧ g * q = q ∧
      IsEssentialIn N (Ideal.span {q}) := by
  let D : Ideal R := Ideal.span {1 - g}
  let G : Ideal R := Ideal.span {g}
  have hcompl : IsCompl G D := IsIdempotentElem.isCompl_span_singleton_one_sub hg
  obtain ⟨e, he, hE⟩ := exists_idem_isEssentialIn hcs (N ⊔ D)
  have hde : (1 - g) * e = 1 - g :=
    span_fix he (hE.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hdg : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg.eq, sub_self]
  let q := e * g
  have hqg : q * g = q := by change (e * g) * g = e * g; rw [mul_assoc, hg.eq]
  have hge : g * e = e - (1 - g) := by
    rw [sub_mul, one_mul] at hde
    exact eq_sub_of_add_eq (by rw [← hde]; abel)
  have hgq : g * q = q := by
    change g * (e * g) = e * g
    rw [← mul_assoc, hge, sub_mul, hdg, sub_zero]
  have hqe : q * e = e - e * (1 - g) := by
    change e * g * e = _
    rw [mul_assoc, hge, mul_sub, he.eq]
  have hq : IsIdempotentElem q := by
    change q * (e * g) = q
    rw [← mul_assoc, hqe, sub_mul, mul_assoc (e : R), hdg, mul_zero, sub_zero]
  have hspan : (Ideal.span {q} : Ideal R) = G ⊓ Ideal.span {e} := by
    ext x
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hq]
    change x * q = x ↔ x ∈ G ∧ x ∈ (Ideal.span {e} : Ideal R)
    constructor
    · intro hx
      have hxg : x * g = x := by
        calc x * g = (x * q) * g := congrArg (· * g) hx.symm
          _ = x := by rw [mul_assoc, hqg, hx]
      refine ⟨(TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr hxg, ?_⟩
      have hdmem : x * e * (1 - g) ∈ D :=
        D.mul_mem_left _ (Ideal.mem_span_singleton_self _)
      have hdmem' := hE.le (Submodule.mem_sup_right hdmem)
      have hxe' : x * e - x * e * (1 - g) = x := by
        calc x * e - x * e * (1 - g) = x * (e * g) := by noncomm_ring
          _ = x := hx
      rw [← hxe']
      exact (Ideal.span {e}).sub_mem ((Ideal.span {e}).mul_mem_left _
        (Ideal.mem_span_singleton_self _)) hdmem'
    · rintro ⟨hxg, hxe⟩
      change x * (e * g) = x
      rw [← mul_assoc, span_fix he hxe, span_fix hg hxg]
  have hGsup : (G ⊓ (N ⊔ D) : Ideal R) = N := by
    rw [inf_comm, sup_inf_assoc_of_le _ hN, disjoint_iff.mp hcompl.disjoint.symm, sup_bot_eq]
  refine ⟨q, hq, hqg, hgq, ?_⟩
  rw [hspan]
  have hess := hE.inf_of_le (inf_le_right : G ⊓ Ideal.span {e} ≤ Ideal.span {e})
  rw [inf_assoc, inf_of_le_right hE.le, hGsup] at hess
  exact hess

private def generatedOp {ι : Type*} (e : ι → R) : Ideal Rᵐᵒᵖ :=
  Ideal.span (Set.range (fun i => op (e i)))

private theorem mem_generatedOp {ι : Type*} (e : ι → R) (i : ι) :
    op (e i) ∈ generatedOp e := Ideal.subset_span ⟨i, rfl⟩

private theorem span_range_mul_zero {ι : Type*} {e : ι → R} {z : R}
    (h : ∀ i, e i * z = 0) {x : R} (hx : x ∈ Ideal.span (Set.range e)) :
    x * z = 0 := by
  have hle : Ideal.span (Set.range e) ≤ LinearMap.ker (LinearMap.mulRight R z) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hle hx

private theorem generatedOp_left_fixed {ι : Type*} {d : ι → R} {g : R}
    (hg : IsIdempotentElem g) (h : ∀ i, g * d i = d i) {x : Rᵐᵒᵖ}
    (hx : x ∈ generatedOp d) : g * unop x = unop x := by
  have hle : generatedOp d ≤ Ideal.span {op g} := by
    rw [generatedOp, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (idem_op hg)).mpr
      (congrArg op (h i))
  exact congrArg unop (span_fix (idem_op hg) (hle hx))

private theorem finite_mul_support {ι κ : Type*} {e : ι → R} {d : κ → R}
    (h : ∀ j, {i | e i * d j ≠ 0}.Finite) {x : Rᵐᵒᵖ}
    (hx : x ∈ generatedOp d) : {i | e i * unop x ≠ 0}.Finite := by
  classical
  refine Submodule.span_induction (p := fun x _ => {i | e i * unop x ≠ 0}.Finite)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact h j
  · simp
  · intro x y _ _ hx hy
    refine (hx.union hy).subset fun i hi => ?_
    by_contra hab
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hab
    exact hi (by rw [unop_add, mul_add, hab.1, hab.2, add_zero])
  · intro a x _ hx
    refine hx.subset fun i hi => ?_
    by_contra hab
    exact hi (by rw [smul_eq_mul, unop_mul, ← mul_assoc, not_not.mp hab, zero_mul])

private theorem eq_zero_of_coords {ι : Type} {d e : ι → R}
    (hcross : ∀ i j, i ≠ j → d i * e j = 0)
    (hself : ∀ i, d i * e i * d i = d i)
    {w : R} (hw : w ∈ Ideal.span (Set.range d)) (hcoord : ∀ i, w * e i = 0) :
    w = 0 := by
  classical
  change w ∈ Submodule.span R (Set.range d) at hw
  rw [← Finsupp.range_linearCombination] at hw
  obtain ⟨a, rfl⟩ := hw
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] at hcoord ⊢
  refine Finset.sum_eq_zero fun i hi => ?_
  have heq := hcoord i
  rw [Finset.sum_mul, Finset.sum_eq_single i] at heq
  · calc a i * d i = ((a i * d i) * e i) * d i := by rw [mul_assoc (a i * d i), mul_assoc (a i), ← mul_assoc (d i), hself i]
      _ = 0 := by rw [heq, zero_mul]
  · intro j _ hj
    rw [mul_assoc, hcross _ _ hj, mul_zero]
  · exact fun h => (h hi).elim

private theorem eq_zero_of_closure_coords {ι : Type} {d e : ι → R} {g z : R}
    (hg : IsIdempotentElem g)
    (hess : IsEssentialIn (Ideal.span (Set.range d)) (Ideal.span {g}))
    (hcross : ∀ i j, i ≠ j → d i * e j = 0)
    (hself : ∀ i, d i * e i * d i = d i) (hzg : z * g = z)
    (hcoord : ∀ i, z * e i = 0) : z = 0 := by
  by_contra hz
  have hspan : (Ideal.span {z} : Ideal R) ≠ ⊥ :=
    fun h => hz (Ideal.span_singleton_eq_bot.mp h)
  apply hess.2 _ (span_mono_of_fix hg hzg) hspan
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  refine eq_zero_of_coords hcross hself hw.1 fun i => ?_
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hw.2
  rw [← ha, mul_assoc, hcoord i, mul_zero]

private theorem not_kills_unit_of_fpf {S : Type v} [Ring S]
    (hfpf : P_79.right R) (φ : R →+* S) {c g : R}
    (hc : IsIdempotentElem c) (hc0 : φ c ≠ 0) (hcent : φ c ∈ Set.center S)
    (hfull : ∃ a b, a * g * b = c)
    (L : Fin 3 → Ideal Rᵐᵒᵖ)
    (hann : ∀ i (z : R), (∀ l ∈ L i, z * unop l = 0) → z = 0)
    (hinter : ∀ z : R, (∀ i, op z ∈ L i) → g * z = 0) : False := by
  classical
  let A : Fin 4 → Ideal Rᵐᵒᵖ := Fin.snoc L (leftAnnihilator {op (1 - c)})
  have hA (i : Fin 3) : A i.castSucc = L i := by simp [A]
  have hB : A (Fin.last 3) = leftAnnihilator {op (1 - c)} := by exact Fin.snoc_last _ _
  let M := (i : Fin 4) → Rᵐᵒᵖ ⧸ A i
  have hFin (i : Fin 4) : Module.Finite Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ A i) :=
    Module.Finite.of_surjective (A i).mkQ (A i).mkQ_surjective
  let : Module.Finite Rᵐᵒᵖ M := inferInstanceAs (Module.Finite Rᵐᵒᵖ ((i : Fin 4) → _))
  have hfaith : FaithfulSMul Rᵐᵒᵖ M := by
    constructor
    intro r s hrs
    have hk (i : Fin 4) (t : R) : op (t * (unop r - unop s)) ∈ A i := by
      let y : (i : Fin 4) → Rᵐᵒᵖ ⧸ A i := Pi.single i (Submodule.Quotient.mk (op t))
      have he : r • y i = s • y i := congrFun (hrs y) i
      simp only [y, Pi.single_eq_same, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq] at he
      have he' : r * op t - s * op t ∈ A i := he
      rw [mul_sub, op_sub, op_mul, op_mul, op_unop, op_unop]
      exact he'
    let x := unop r - unop s
    have hxg : ∀ t : R, g * (t * x) = 0 :=
      fun t => hinter _ fun i => hA i ▸ hk i.castSucc t
    have hxc : (1 - c) * x = 0 := by
      have hx := hk (Fin.last 3) 1
      rw [one_mul, hB] at hx
      exact congrArg unop (hx _ rfl)
    obtain ⟨a, b, hab⟩ := hfull
    have hcx : c * x = 0 := by rw [← hab, mul_assoc _ b x, mul_assoc a g, hxg b, mul_zero]
    have hxzero : x = 0 := by
      rw [sub_mul, one_mul, hcx, sub_zero] at hxc
      exact hxc
    exact unop_injective (sub_eq_zero.mp hxzero)
  let := hfaith
  let I : Ideal Rᵐᵒᵖ := Ideal.comap φ.op (leftAnnihilator {op (φ c)})
  have htrace (i : Fin 4) (f : (Rᵐᵒᵖ ⧸ A i) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (y : Rᵐᵒᵖ ⧸ A i) :
      f y ∈ I := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [FPFKasch.apply_mk_eq_mul]
    apply I.mul_mem_left
    have hz (l : Rᵐᵒᵖ) (hl : l ∈ A i) : (f (Submodule.Quotient.mk 1)).unop * l.unop = 0 :=
      congrArg unop (FPFKasch.mul_apply_mk_one_eq_zero f hl)
    refine Fin.lastCases ?_ (fun j => ?_) i f hz
    · intro f hz
      have hcmem : op c ∈ A (Fin.last 3) := by
        rw [hB]
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        change op ((1 - c) * c) = 0
        rw [sub_mul, one_mul, hc.eq, sub_self, op_zero]
      have hzero : (f (Submodule.Quotient.mk 1)).unop * c = 0 := hz (op c) hcmem
      have hcomm := Semigroup.mem_center_iff.mp hcent
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      change op (φ c * φ (f (Submodule.Quotient.mk 1)).unop) = 0
      rw [← hcomm, ← map_mul, hzero, map_zero, op_zero]
    · intro f hz
      have hz0 : (f (Submodule.Quotient.mk 1)).unop = 0 :=
        hann j _ fun l hl => hz l (by rwa [hA])
      have hzero : f (Submodule.Quotient.mk 1) = 0 := unop_injective hz0
      exact hzero ▸ I.zero_mem
  have hone := FPFKasch.one_mem_of_trace hfpf (N := M) I fun f y => by
    change f y ∈ I
    rw [← Finset.univ_sum_single y, map_sum]
    refine I.sum_mem fun i _ => ?_
    change f (Pi.single i (y i)) ∈ I
    change (((i : Fin 4) → Rᵐᵒᵖ ⧸ A i) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) at f
    simpa only [LinearMap.comp_apply, LinearMap.single_apply] using
      htrace i (f ∘ₗ LinearMap.single Rᵐᵒᵖ (fun i => Rᵐᵒᵖ ⧸ A i) i) (y i)
  exact hc0 (congrArg unop (show φ.op 1 * op (φ c) = 0 from hone _ rfl) |>
    fun h => by simpa using h)



private theorem exists_graph_test (hcs : IsCSRing R) {g : R} (hg : IsIdempotentElem g)
    (E : ℕ → ℕ → R) (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hleft : ∀ i j, g * E i j = E i j) (hright : ∀ i j, E i j * g = E i j)
    (a b : ℕ → ℕ) (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) :
    ∃ L : Ideal Rᵐᵒᵖ,
      (∀ x ∈ L, g * unop x = unop x) ∧
      (∀ z : R, (∀ x ∈ L, z * unop x = 0) → z * g = 0) ∧
      (∀ x : Rᵐᵒᵖ, x ∈ generatedOp (fun i => E i i) → x ∈ L →
        ∀ j, E (b j) (b j) * unop x = 0) := by
  classical
  let h := fun i => b (Nat.unpair i).1
  let d := fun i => E (a i) (a i) + E (a i) (h i)
  let N : Ideal R := Ideal.span (Set.range d)
  have hr i : d i * g = d i := by simp only [d, add_mul, hright]
  have hN : N ≤ Ideal.span {g} := by
    change Ideal.span (Set.range d) ≤ Ideal.span {g}
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr (hr i)
  obtain ⟨q, hq, hqg, hgq, hess⟩ := exists_relative_closure hcs hg hN
  have hdq (i : ℕ) : d i * q = d i :=
    span_fix hq (hess.le (Ideal.subset_span ⟨i, rfl⟩))
  have hdsub (i : ℕ) : d i * (g - q) = 0 := by rw [mul_sub, hr, hdq, sub_self]
  let s := fun i : Option ℕ => i.elim (g - q) (fun x => E (a x) (a x))
  let L := generatedOp s
  have hd0 (i j : ℕ) (hij : i ≠ j) : d i * E (a j) (a j) = 0 := by
    have hi : a i ≠ a j := fun eq => hij (ha eq)
    simp [d, add_mul, hE, hi, Ne.symm (hab j _), h]
  have hdself (i : ℕ) : d i * E (a i) (a i) = E (a i) (a i) := by
    simp [d, add_mul, hE, Ne.symm (hab i _), h]
  have hrec (i : ℕ) : d i * E (a i) (a i) * d i = d i := by
    simp [hdself, d, mul_add, hE]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx
    refine generatedOp_left_fixed hg (d := s) ?_ hx
    intro j
    cases j with
    | none => change g * (g - q) = g - q; rw [mul_sub, hg.eq, hgq]
    | some i => exact hleft _ _
  · intro z hz
    have hzsub : z * (g - q) = 0 := hz _ (mem_generatedOp s none)
    have hzq : z * g = z * q := by rwa [mul_sub, sub_eq_zero] at hzsub
    have hzgq : (z * g) * q = z * g := by rw [mul_assoc, hgq, ← hzq]
    refine eq_zero_of_closure_coords hq hess hd0 hrec hzgq fun i => ?_
    rw [mul_assoc, hleft]
    exact hz _ (mem_generatedOp s (some i))
  · intro x hx hxL j
    have hsupp₀ : {i | E i i * unop x ≠ 0}.Finite :=
      finite_mul_support (d := fun i => E i i) (e := fun i => E i i) (fun j =>
        (Set.finite_singleton j).subset fun i hi => by
          simp only [Set.mem_singleton_iff]
          by_contra hij
          exact hi (by simp [hE, hij])) hx
    have hsupp₀' : {i | E (a i) (a i) * unop x ≠ 0}.Finite :=
      hsupp₀.preimage ha.injOn
    have hsupp₁ : {i | d i * unop x ≠ 0}.Finite :=
      finite_mul_support (d := s) (e := d) (fun k => by
        cases k with
        | none =>
          change {i | d i * (g - q) ≠ 0}.Finite
          simp [hdsub]
        | some l =>
          refine (Set.finite_singleton l).subset fun i hi => ?_
          simp only [Set.mem_singleton_iff]
          by_contra hil
          exact hi (hd0 _ _ hil)) hxL
    let bad := {i | E (a i) (a i) * unop x ≠ 0} ∪ {i | d i * unop x ≠ 0}
    have hpair : Function.Injective (fun k => Nat.pair j k) := by
      intro k l hkl
      have := congrArg Nat.unpair hkl
      simpa using this
    obtain ⟨k, hk⟩ := ((hsupp₀'.union hsupp₁).preimage hpair.injOn).exists_notMem
    let i := Nat.pair j k
    have hi : i ∉ bad := hk
    have htarget : h i = b j := by simp [h, i, Nat.unpair_pair]
    have hi₀ : E (a i) (a i) * unop x = 0 := by
      by_contra hne
      exact hi (Or.inl hne)
    have hi₁ : d i * unop x = 0 := by
      by_contra hne
      exact hi (Or.inr hne)
    have hi₂ : E (a i) (b j) * unop x = 0 := by
      simp only [d, htarget, add_mul, hi₀, zero_add] at hi₁
      exact hi₁
    calc E (b j) (b j) * unop x = (E (b j) (a i) * E (a i) (b j)) * unop x := by
          simp [hE]
      _ = 0 := by rw [mul_assoc, hi₂, mul_zero]

private theorem enlarge_test {g : R} (hg : IsIdempotentElem g) {L : Ideal Rᵐᵒᵖ}
    (hfix : ∀ x ∈ L, g * unop x = unop x)
    (hann : ∀ z : R, (∀ x ∈ L, z * unop x = 0) → z * g = 0) :
    let A := L ⊔ Ideal.span {op (1 - g)}
    (∀ z : R, (∀ x ∈ A, z * unop x = 0) → z = 0) ∧
    (∀ z : R, op z ∈ A → op (g * z) ∈ L) := by
  intro A
  constructor
  · intro z hz
    have hzg := hann z (fun x hx => hz x (Submodule.mem_sup_left hx))
    have hzc := hz _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self (op (1 - g))))
    change z * (1 - g) = 0 at hzc
    rwa [mul_sub, mul_one, hzg, sub_zero] at hzc
  · intro z hz
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
    have hyfix : (1 - g) * unop y = unop y :=
      congrArg unop (span_fix (idem_op hg.one_sub) hy)
    have hy0 : g * unop y = 0 := by
      rw [← hyfix, ← mul_assoc, mul_sub, mul_one, hg.eq, sub_self, zero_mul]
    have hxy' := congrArg unop hxy
    change unop x + unop y = z at hxy'
    rw [← hxy', mul_add, hfix _ hx, hy0, add_zero, op_unop]
    exact hx


private theorem exists_matrix_units {c : R} (hc : IsIdempotentElem c)
    (hpi : CuntzRegular.PInf c) :
    ∃ a b : ℕ → R, (∀ i j, b i * a j = if i = j then c else 0) ∧
      (∀ i, a i * c = a i) ∧ (∀ i, c * b i = b i) := by
  classical
  obtain ⟨s₁, s₂, t₁, t₂, hs₁, hs₁', hs₂, hs₂', ht₁, ht₁', ht₂, ht₂',
    h11, h12, h21, h22⟩ := hpi
  let s' : hc.Corner := ⟨s₁, (Subsemigroup.mem_corner_iff hc).mpr ⟨hs₁, hs₁'⟩⟩
  let t' : hc.Corner := ⟨t₁, (Subsemigroup.mem_corner_iff hc).mpr ⟨ht₁, ht₁'⟩⟩
  let S : ℕ → hc.Corner := fun k => s' ^ k
  let T : ℕ → hc.Corner := fun k => t' ^ k
  let s : hc.Corner := ⟨s₂, (Subsemigroup.mem_corner_iff hc).mpr ⟨hs₂, hs₂'⟩⟩
  let t : hc.Corner := ⟨t₂, (Subsemigroup.mem_corner_iff hc).mpr ⟨ht₂, ht₂'⟩⟩
  have hk (i : ℕ) : T i * S i = 1 :=
    _root_.pow_mul_pow_eq_one i (show t' * s' = 1 from Subtype.ext h11)
  have hTs (i : ℕ) : T (i + 1) * s = 0 := by
    change t' ^ (i + 1) * s = 0
    rw [pow_succ, mul_assoc, show t' * s = 0 from Subtype.ext h12, mul_zero]
  have htS (i : ℕ) : t * S (i + 1) = 0 := by
    change t * s' ^ (i + 1) = 0
    rw [pow_succ', ← mul_assoc, show t * s' = 0 from Subtype.ext h21, zero_mul]
  have hprod (i j : ℕ) : (t * T i) * (S j * s) = if i = j then 1 else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have hs : S (i + k + 1) = S i * S (k + 1) := by
        change s' ^ (i + k + 1) = _
        rw [add_assoc, pow_add]
      rw [hs, show (t * T i) * (S i * S (k + 1) * s) =
        t * (T i * S i) * S (k + 1) * s by noncomm_ring, hk, mul_one, htS, zero_mul,
        ite_eq_right (by omega)]
    · rw [ite_eq_left rfl, show (t * T i) * (S i * s) = t * (T i * S i) * s by noncomm_ring,
        hk, mul_one]
      exact Subtype.ext h22
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hji
      have ht : T (j + k + 1) = T (k + 1) * T j := by
        change t' ^ (j + k + 1) = _
        rw [show j + k + 1 = (k + 1) + j by omega, pow_add]
      rw [ht, show (t * (T (k + 1) * T j)) * (S j * s) =
        t * (T (k + 1) * (T j * S j) * s) by noncomm_ring, hk, mul_one, hTs, mul_zero,
        ite_eq_right (by omega)]
  refine ⟨fun i => (S i * s).val, fun i => (t * T i).val, ?_,
    fun i => Corner.val_mul hc _, fun i => Corner.mul_val hc _⟩
  intro i j
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    have h := hprod i j
    rw [ite_eq_left hij] at h
    exact congrArg Subtype.val h
  · rw [ite_eq_right hij]
    have h := hprod i j
    rw [ite_eq_right hij] at h
    exact congrArg Subtype.val h

/-- In a right FPF left CS ring no properly infinite idempotent has nonzero central image.
The proof uses three cyclic quotients with zero trace, constructed from the even and odd
graphs of infinitely many equivalent idempotents. A complementary projective completes
the faithful module while its trace is killed by the central image. -/
theorem false_of_central_pInf {S : Type v} [Ring S] (hfpf : P_79.right R)
    (hcs : IsCSRing R) (φ : R →+* S) {c : R} (hc : IsIdempotentElem c)
    (hc0 : φ c ≠ 0) (hcent : φ c ∈ Set.center S) (hpi : CuntzRegular.PInf c) : False := by
  classical
  obtain ⟨a, b, hab, hac, hcb⟩ := exists_matrix_units hc hpi
  let F := fun i j => a i * b j
  have hF : ∀ i j k l, F i j * F k l = if j = k then F i l else 0 := by
    intro i j k l
    change (a i * b j) * (a k * b l) = _
    rw [show (a i * b j) * (a k * b l) = a i * (b j * a k) * b l by noncomm_ring, hab]
    split <;> simp [F, hac]
  let W : Ideal R := Ideal.span (Set.range (fun i => F i i))
  obtain ⟨g, hg, hW⟩ := exists_idem_isEssentialIn hcs W
  have hdiag (i : ℕ) : F i i * g = F i i :=
    span_fix hg (hW.le (Ideal.subset_span ⟨i, rfl⟩))
  have hFg (i j : ℕ) : F i j * g = F i j := by
    calc F i j * g = (F i j * F j j) * g := by simp [hF]
      _ = _ := by rw [mul_assoc, hdiag, hF, ite_eq_left rfl]
  let E := fun i j => g * F i j
  have hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    change (g * F i j) * (g * F k l) = _
    rw [show (g * F i j) * (g * F k l) = g * ((F i j * g) * F k l) by noncomm_ring, hFg, hF]
    split <;> simp [E]
  have hleft (i j : ℕ) : g * E i j = E i j := by
    change g * (g * F i j) = g * F i j
    rw [← mul_assoc, hg.eq]
  have hright (i j : ℕ) : E i j * g = E i j := by
    change (g * F i j) * g = g * F i j
    rw [mul_assoc, hFg]
  have hWe : Ideal.span (Set.range (fun i => E i i)) = W := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact W.mul_mem_left g (Ideal.subset_span ⟨i, rfl⟩)
    · change Ideal.span (Set.range (fun i => F i i)) ≤ _
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have heq : F i i * E i i = F i i := by
        change F i i * (g * F i i) = F i i
        rw [← mul_assoc, hdiag, hF, ite_eq_left rfl]
      change F i i ∈ Ideal.span (Set.range fun i => E i i)
      rw [← heq]
      exact (Ideal.span (Set.range fun i => E i i)).mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  let L₀ := generatedOp (fun i => E i i)
  have hzerodiag (z : R) (hzg : z * g = z) (hz : ∀ i, z * E i i = 0) : z = 0 := by
    refine eq_zero_of_closure_coords hg (hWe ▸ hW)
      (fun i j h => ?_) (fun i => ?_) hzg hz
    · rw [hE, ite_eq_right h]
    · rw [hE, ite_eq_left rfl, hE, ite_eq_left rfl]
  have hfix₀ : ∀ x ∈ L₀, g * unop x = unop x :=
    fun _ hx => generatedOp_left_fixed hg (fun i => hleft i i) hx
  have hann₀ : ∀ z : R, (∀ x ∈ L₀, z * unop x = 0) → z * g = 0 := by
    intro z hz
    apply hzerodiag _ (by rw [mul_assoc, hg.eq])
    intro i
    rw [mul_assoc, hleft]
    exact hz _ (mem_generatedOp (fun i => E i i) i)
  obtain ⟨L₁, hfix₁, hann₁, hhalf₁⟩ := exists_graph_test hcs hg E hE hleft hright
    (fun i => 2 * i) (fun i => 2 * i + 1) (fun _ _ h => by dsimp at h; omega) (fun _ _ => by dsimp; omega)
  obtain ⟨L₂, hfix₂, hann₂, hhalf₂⟩ := exists_graph_test hcs hg E hE hleft hright
    (fun i => 2 * i + 1) (fun i => 2 * i) (fun _ _ h => by dsimp at h; omega) (fun _ _ => by dsimp; omega)
  let L : Fin 3 → Ideal Rᵐᵒᵖ := ![L₀, L₁, L₂]
  let J : Fin 3 → Ideal Rᵐᵒᵖ := fun i => L i ⊔ Ideal.span {op (1 - g)}
  have htest (i : Fin 3) :
      (∀ z : R, (∀ x ∈ J i, z * unop x = 0) → z = 0) ∧
        (∀ z : R, op z ∈ J i → op (g * z) ∈ L i) := by
    fin_cases i
    · exact enlarge_test hg hfix₀ hann₀
    · exact enlarge_test hg hfix₁ hann₁
    · exact enlarge_test hg hfix₂ hann₂
  apply not_kills_unit_of_fpf hfpf φ hc hc0 hcent _ J (fun i => (htest i).1)
  · intro z hz
    have h₀ := (htest 0).2 z (hz 0)
    have h₁ := (htest 1).2 z (hz 1)
    have h₂ := (htest 2).2 z (hz 2)
    have hcoords : ∀ i, E i i * (g * z) = 0 := by
      intro i
      have hi : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
      rcases hi with hi | hi
      · rw [hi]
        exact hhalf₂ _ h₀ h₂ _
      · rw [hi]
        exact hhalf₁ _ h₀ h₁ _
    -- The coordinate tests are on the right-ideal sum, where finite support reconstructs it.
    change op (g * z) ∈ generatedOp (fun i => E i i) at h₀
    have hgen : ∀ i, op (E i i) * op (E i i) = op (E i i) := fun i =>
      congrArg op (show E i i * E i i = E i i by simp [hE])
    have hzero : op (g * z) = 0 := by
      refine eq_zero_of_coords (e := fun i => op (E i i)) (d := fun i => op (E i i))
        (fun i j hij => ?_) (fun i => by rw [hgen, hgen]) h₀ fun i => ?_
      · rw [← op_mul, hE, ite_eq_right (Ne.symm hij), op_zero]
      · rw [← op_mul, hcoords, op_zero]
    exact op_injective (hzero.trans op_zero.symm)
  · refine ⟨b 0, a 0, ?_⟩
    have hbF : b 0 * F 0 0 = b 0 := by
      change b 0 * (a 0 * b 0) = b 0
      rw [← mul_assoc, hab, ite_eq_left rfl, hcb]
    have hbg : b 0 * g = b 0 := by
      calc b 0 * g = (b 0 * F 0 0) * g := by rw [hbF]
        _ = _ := by rw [mul_assoc, hdiag, hbF]
    rw [hbg, hab, ite_eq_left rfl]

end DartLean.FPFOppositeCS
