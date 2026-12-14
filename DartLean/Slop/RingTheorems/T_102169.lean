module

public import DartLean.Slop.FPF.FPFSocleFinite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import DartLean.Slop.Divisibility.BezoutSemiperfectCompressible
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingProperties.P_179.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Left Bézout right FPF rings are left mininjective

The graph of the Schur evaluations gives all endomorphisms into a nonzero
invariant subspace of the hom space. The left Bézout action image forces that
subspace to be the whole hom space, so a map from the minimal left ideal is
right multiplication. A search found no published source for the implication.
-/

/-! ## Evaluation over the Schur division ring

Left scalar multiplication isolates any one coordinate of finitely many
evaluations on a Schur basis. This makes the right ideal omitting one basis
coordinate core-free and lets the FPF trace argument bound the Schur dimension.
-/

namespace DartLean.CrossedFPFMin

open Module MulOpposite FPFSocle

universe u

variable {R : Type u} [Ring R] (S : Ideal R)

abbrev Hom := S →ₗ[R] R
abbrev Schur := Module.End R S

/-- The right action on maps out of a simple ideal, represented as a left action of the opposite
ring. -/
def rightAction : Rᵐᵒᵖ →+* Module.End (Schur S)ᵐᵒᵖ (Hom S) where
  toFun r := rmul S r.unop
  map_zero' := by ext f x; simp [rmul_apply]
  map_one' := by ext f x; simp [rmul_apply]
  map_add' r s := by ext f x; simp [rmul_apply, mul_add]
  map_mul' r s := by ext f x; simp [rmul_apply, mul_assoc]

scoped instance rightModule : Module Rᵐᵒᵖ (Hom S) := Module.compHom (Hom S) (rightAction S)

/-- Evaluation at one element of the simple ideal is right linear. -/
def evAt (x : S) : Hom S →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun f := op (f x)
  map_add' f g := by simp
  map_smul' r f := by
    change op (rmul S r.unop f x) = r * op (f x)
    rw [rmul_apply, op_mul, op_unop]

variable {S}

/-- Sum evaluations at the indicated Schur basis vectors. -/
noncomputable def ev {ι : Type u} (b : ι → S) : (ι →₀ Hom S) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
  Finsupp.lsum ℕ (fun i => evAt S (b i))

theorem unop_ev {ι : Type u} (b : ι → S) (f : ι →₀ Hom S) :
    (ev b f).unop = ∑ i ∈ f.support, f i (b i) := by
  rw [ev, Finsupp.lsum_apply, Finsupp.sum, Finset.unop_sum]
  rfl

@[simp]
theorem unop_ev_single {ι : Type u} (b : ι → S) (i : ι) (f : Hom S) :
    (ev b (Finsupp.single i f)).unop = f (b i) := by
  classical
  rw [unop_ev]
  change (Finsupp.single i f).sum (fun j g => g (b j)) = _
  exact Finsupp.sum_single_index (LinearMap.zero_apply (b i))

variable [IsSimpleModule R S]

theorem eval_init_injective {x : S} (hx : x ≠ 0) :
    Function.Injective (fun f : Hom S => f x) := by
  intro f g h
  have hf : (f - g) x = 0 := sub_eq_zero.mpr h
  by_contra hfg
  exact hx ((LinearMap.injective_of_ne_zero (sub_ne_zero.mpr hfg)) (hf.trans (map_zero _).symm))

private theorem exists_select {ι : Type u} [DecidableEq ι] (b : Basis ι (Schur S) S) (F : Finset ι) (i : ι)
    (t : S) : ∃ r : R, ∀ j ∈ F, r • b j = if j = i then t else 0 := by
  classical
  obtain ⟨r, hr⟩ := jacobson_density ((b.coord i).smulRight t) (F.image b)
  refine ⟨r, fun j hj => ?_⟩
  rw [← hr (b j) (Finset.mem_image_of_mem b hj)]
  by_cases h : j = i <;> simp [h, Ne.symm, Basis.coord_apply]

omit [IsSimpleModule R S] in
private theorem left_mul_ev_eq {ι : Type u} [DecidableEq ι] (b : Basis ι (Schur S) S) (f : ι →₀ Hom S)
    (i : ι) (t : S) {r : R} (hr : ∀ j ∈ f.support, r • b j = if j = i then t else 0) :
    r * (ev b f).unop = f i t := by
  classical
  rw [unop_ev, Finset.mul_sum]
  calc
    _ = ∑ j ∈ f.support, if j = i then f j t else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← smul_eq_mul, ← map_smul, hr j hj]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.mp h]
        rfl

/-- Evaluations on different Schur basis vectors are independent over the right ring action. -/
theorem ev_injective {ι : Type u} (b : Basis ι (Schur S) S) : Function.Injective (ev b) := by
  classical
  intro f g h
  have hf0 : ev b (f - g) = 0 := (map_sub (ev (⇑b)) f g).trans (sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  ext i x
  obtain ⟨r, hr⟩ := exists_select b (f - g).support i x
  have h := left_mul_ev_eq b (f - g) i x hr
  simpa [hf0] using h.symm

private theorem left_mul_ev_mem_off {ι : Type u} (b : Basis ι (Schur S) S) (i : ι)
    (f : ι →₀ Hom S)
    (h : ∀ r : R, ∃ d : ι →₀ Hom S, d i = 0 ∧ r * (ev b f).unop = (ev b d).unop) :
    f = 0 := by
  classical
  ext j x
  obtain ⟨r, hr⟩ := exists_select b f.support j (b i)
  obtain ⟨d, hi, hd⟩ := h r
  have hd' : ev b (Finsupp.single i (f j)) = ev b d := by
    apply unop_injective
    rw [← hd, left_mul_ev_eq b f j (b i) hr, unop_ev_single]
  have hker := congrArg (fun q : ι →₀ Hom S => q i) (ev_injective b hd')
  have hj : f j = 0 := by simpa [hi] using hker
  simp [hj]

/-- An embedded simple left ideal of a right FPF ring is finite dimensional over its endomorphisms. -/
theorem finite_simple_over_schur (hfpf : P_79.right R) :
    Module.Finite (Schur S) S := by
  classical
  let b := Module.Free.chooseBasis (Schur S) S
  let ι := Module.Free.ChooseBasisIndex (Schur S) S
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  have he : Nonempty ι := b.index_nonempty
  let i : ι := Classical.choice he
  let B : Ideal Rᵐᵒᵖ := (LinearMap.ker (Finsupp.lapply i)).map (ev b)
  have hcore (r : Rᵐᵒᵖ) (h : ∀ s, r * s ∈ B) : r = 0 := by
    obtain ⟨f, _, he⟩ := h 1
    have he' : (ev b f).unop = r.unop := by simpa using congrArg unop he
    have hzero : f = 0 := left_mul_ev_mem_off b i f fun a => by
      obtain ⟨d, hd, heq⟩ := h (op a)
      refine ⟨d, LinearMap.mem_ker.mp hd, ?_⟩
      rw [he']
      simpa using (congrArg unop heq).symm
    apply unop_injective
    rw [← he', hzero, map_zero, unop_zero]
  obtain ⟨n, a, c, a', c', hc, hc', hs⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf B B (fun r hr _ => hcore r hr)
  let p := b.coord i
  have hdecomp (s : S) : s - p s • b i = ∑ j ∈ (b.repr s).support.erase i, b.repr s j • b j := by
    have he : ∑ j ∈ (b.repr s).support, b.repr s j • b j = s := b.linearCombination_repr s
    by_cases hi : i ∈ (b.repr s).support
    · have hsum := Finset.sum_erase_add _ (fun j => b.repr s j • b j) hi
      rw [he, ← eq_sub_iff_add_eq] at hsum
      exact hsum.symm
    · have hi0 := Finsupp.notMem_support_iff.mp hi
      change s - b.repr s i • b i = _
      rw [hi0, zero_smul, sub_zero, Finset.erase_eq_of_notMem hi, he]
  have hkill (z : Rᵐᵒᵖ) (hz : ∀ l ∈ B, l * z = 0) (j : ι) (hj : j ≠ i) :
      z.unop • b j = 0 := by
    have hmem : ev b (Finsupp.single j S.subtype) ∈ B :=
      ⟨Finsupp.single j S.subtype, LinearMap.mem_ker.mpr (Finsupp.single_eq_of_ne hj.symm), rfl⟩
    have hz' := congrArg unop (hz _ hmem)
    rw [unop_mul, unop_ev_single, unop_zero] at hz'
    exact Subtype.ext hz'
  have hmul (z : Rᵐᵒᵖ) (hz : ∀ l ∈ B, l * z = 0) (s : S) :
      z.unop • s = p s • (z.unop • b i) := by
    have hh := congrArg (z.unop • ·) (hdecomp s)
    rw [smul_sub, Finset.smul_sum, smul_comm z.unop (p s)] at hh
    refine sub_eq_zero.mp (hh.trans (Finset.sum_eq_zero fun j hj => ?_))
    rw [smul_comm z.unop (b.repr s j), hkill z hz j (Finset.mem_erase.mp hj).1, smul_zero]
  let X : Fin n ⊕ Fin n → S := Sum.elim (fun j => (c j).unop • b i) (fun j => (c' j).unop • b i)
  let W := Submodule.span (Schur S) (Set.range X)
  have hsW (s : S) : s ∈ W := by
    have hh : s = ∑ j, ((c j).unop • ((a j).unop • s) +
        (c' j).unop • ((a' j).unop • s)) := by
      have hh := congrArg (fun r : Rᵐᵒᵖ => r.unop • s) hs
      simpa only [Finset.unop_sum, unop_add, unop_mul, unop_one, one_smul, Finset.sum_smul,
        add_smul, mul_smul] using hh.symm
    rw [hh]
    refine W.sum_mem fun j _ => W.add_mem ?_ ?_
    · rw [hmul _ (hc j)]
      exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    · rw [hmul _ (hc' j)]
      exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  constructor
  rw [← Submodule.eq_top_iff'.mpr hsW]
  exact Submodule.fg_span (Set.finite_range X)

end DartLean.CrossedFPFMin

/-! ## Schur multiplicity in a left Bézout ring

An independent tuple of homomorphisms from one simple left ideal embeds its
direct power in the ring. Left Bézoutness makes this copy cyclic. The
coordinates of any cyclic generator are Schur independent.
-/

namespace DartLean.CrossedFPFMin

open Module MulOpposite FPFSocle

universe u w

variable {R : Type u} [Ring R] {S : Ideal R} [IsSimpleModule R S]

/-- Summing the evaluations of Schur independent maps on a tuple gives an injective map. -/
theorem sum_eval_eq_zero {ι : Type w} [Fintype ι] {v : ι → Hom S}
    (hv : LinearIndependent (Schur S)ᵐᵒᵖ v) (x : ι → S)
    (hx : ∑ i, v i (x i) = 0) : x = 0 := by
  classical
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  funext i
  change x i = 0
  by_contra hi
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero (Schur S) hi
  obtain ⟨r, hr⟩ := jacobson_density (p.smulRight s) (Finset.univ.image x)
  have he (j : ι) : p (x j) • s = r • x j := hr _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
  have hsum : ∑ j : ι, op (p (x j)) • v j = 0 := by
    apply eval_init_injective hs
    simp only [LinearMap.sum_apply, op_smul_apply, unop_op, ← Module.End.smul_def, he,
      map_smul, ← Finset.smul_sum, hx, smul_zero, LinearMap.zero_apply]
  have h := (Fintype.linearIndependent_iff.mp hv) _ hsum i
  exact hp (op_injective (h.trans op_zero.symm))

theorem card_le_schur_of_independent [IsBezout R] [Module.Finite (Schur S) S] {ι : Type w}
    [Fintype ι] {v : ι → Hom S} (hv : LinearIndependent (Schur S)ᵐᵒᵖ v) :
    Fintype.card ι ≤ Module.finrank (Schur S) S := by
  classical
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let Ψ : (ι → S) →ₗ[R] R := {
    toFun x := ∑ i, v i (x i)
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_smul' r x := by simp [Finset.mul_sum] }
  have hinj : Function.Injective Ψ :=
    (LinearMap.ker_eq_bot (f := Ψ)).mp
      (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr
        (sum_eval_eq_zero hv x (LinearMap.mem_ker.mp hx)))
  have : Module.Finite R S :=
    ⟨⟨{s}, by simpa using IsSimpleModule.span_singleton_eq_top R hs⟩⟩
  have : Ψ.range.IsPrincipal := IsBezout.isPrincipal_of_FG _
    (by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _)
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal Ψ.range
  obtain ⟨q, hq⟩ := show d ∈ Ψ.range by rw [hd]; exact Submodule.mem_span_singleton_self d
  have hgen (x : ι → S) : ∃ r : R, r • q = x := by
    have hm : Ψ x ∈ Ψ.range := ⟨x, rfl⟩
    rw [hd] at hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨r, hinj (by rw [map_smul, hq, hr])⟩
  have hqi : LinearIndependent (Schur S) q := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    let z : ι → S := Pi.single i s
    obtain ⟨r, hr⟩ := hgen z
    have hzero : ∑ j, a j • z j = 0 := by
      simp only [← hr, Pi.smul_apply, smul_comm (a _ : Schur S) r, ← Finset.smul_sum, ha, smul_zero]
    have haz : a i • s = 0 := by
      calc
        _ = a i • z i := by rw [show z i = s by simp [z]]
        _ = ∑ j, a j • z j := by
          symm
          refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
          change a j • (Pi.single i s : ι → S) j = 0
          rw [Pi.single_eq_of_ne hj, smul_zero]
        _ = 0 := hzero
    exact (smul_eq_zero.mp haz).resolve_right hs
  exact hqi.fintype_card_le_finrank

/-- Left Bézoutness bounds the multiplicity space by the finite Schur dimension of the simple
ideal. -/
theorem finite_hom_over_schur [IsBezout R] [Module.Finite (Schur S) S] :
    Module.Finite (Schur S)ᵐᵒᵖ (Hom S) := by
  classical
  let ι := Module.Free.ChooseBasisIndex (Schur S)ᵐᵒᵖ (Hom S)
  let b := Module.Free.chooseBasis (Schur S)ᵐᵒᵖ (Hom S)
  have hι : Finite ι := Finite.of_not_infinite fun h => by
    let n := Module.finrank (Schur S) S
    let f : Fin (n + 1) ↪ ι :=
      (Fin.valEmbedding : Fin (n + 1) ↪ ℕ).trans (Infinite.natEmbedding ι)
    have hc := card_le_schur_of_independent (b.linearIndependent.comp f f.injective)
    rw [Fintype.card_fin] at hc
    exact Nat.not_succ_le_self n hc
  let : Fintype ι := Fintype.ofFinite ι
  exact Module.Finite.of_basis b

end DartLean.CrossedFPFMin

/-! ## The right FPF graph on a Schur basis

The quotient of a finite free right module by the rows of the two Schur bases
has trace annihilating the embedded simple on the left. FPF then supplies a
nonzero two-sided ideal acting as zero on that quotient. Projecting one
evaluation coordinate makes every tuple of maps into that ideal realizable by
a common right multiplier.
-/

namespace DartLean.CrossedFPFMin

open Module MulOpposite FPFSocle
open scoped CrossedFPFMin

universe u

variable {R : Type u} [Ring R] {S : Ideal R} [IsSimpleModule R S]

private theorem ev_mem_isotypic {ι : Type u} (b : ι → S) (f : ι →₀ Hom S) :
    (ev b f).unop ∈ isotypicComponent R R S := by
  rw [unop_ev]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : LinearMap.range (f i) ≤ isotypicComponent R R S := by
    obtain hinj | heq := (f i).injective_or_eq_zero
    · exact le_sSup ⟨(LinearEquiv.ofInjective _ hinj).symm⟩
    · simp [heq]
  exact h ⟨b i, rfl⟩

/-- All assignments of values in one nonzero invariant subspace of the hom space are realized by
right multiplication. -/
theorem exists_subspace_with_action [Module.Finite (Schur S) S] (hfpf : P_79.right R)
    {κ : Type u} [Finite κ] [Nonempty κ] (v : Basis κ (Schur S)ᵐᵒᵖ (Hom S)) :
    ∃ W : Submodule (Schur S)ᵐᵒᵖ (Hom S), W ≠ ⊥ ∧ IsInv S W ∧
      ∀ w : κ → W, ∃ r : R, ∀ i, rmul S r (v i) = (w i : Hom S) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  let ι := Module.Free.ChooseBasisIndex (Schur S) S
  let b := Module.Free.chooseBasis (Schur S) S
  let : Fintype ι := Fintype.ofFinite ι
  have hb₀ : Nonempty ι := b.index_nonempty
  let j₀ : ι := Classical.choice hb₀
  let E : (κ → (ι →₀ Hom S)) →ₗ[Rᵐᵒᵖ] (κ → Rᵐᵒᵖ) :=
    LinearMap.pi fun i => (ev b).comp (LinearMap.proj i)
  let row (j : ι) (i : κ) : ι →₀ Hom S := Finsupp.single j (v i)
  let G₀ : Submodule Rᵐᵒᵖ (κ → (ι →₀ Hom S)) := Submodule.span _ (Set.range row)
  let G : Submodule Rᵐᵒᵖ (κ → Rᵐᵒᵖ) := G₀.map E
  let Q := (κ → Rᵐᵒᵖ) ⧸ G
  let π : (κ → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Q := G.mkQ
  have π_surj : Function.Surjective π := G.mkQ_surjective
  let K : Ideal R := {
    carrier := {z | ∀ q : Q, op z • q = 0}
    zero_mem' := fun q => by simp
    add_mem' := fun hz hy q => by rw [op_add, add_smul, hz, hy, zero_add]
    smul_mem' r z hz q := by rw [smul_eq_mul, op_mul, mul_smul, hz] }
  have hKrc : RightClosed K := fun z hz r q => by
    rw [op_mul, mul_smul, hz, smul_zero]
  have hann (f : Q →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (q : Q) (s : S) :
      (f q).unop • s = 0 := by
    let a (i : κ) := (f (π (Pi.single i 1))).unop
    have hcoeff (x : κ → Rᵐᵒᵖ) : (f (π x)).unop = ∑ i, a i * (x i).unop := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp only [map_sum, Finset.unop_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (x i) = x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      rw [map_smul, map_smul, smul_eq_mul, unop_mul]
    have hkill (i : κ) (j : ι) : a i • b j = 0 := by
      have hrow : E (row j) ∈ G :=
        ⟨row j, Submodule.subset_span (Set.mem_range_self j), rfl⟩
      have hzero : π (E (row j)) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr hrow
      have hrel := hcoeff (E (row j))
      rw [hzero, map_zero, unop_zero] at hrel
      have heval (k : κ) : ((E (row j)) k).unop = v k (b j) := by
        change (ev (⇑b) (Finsupp.single j (v k))).unop = _
        rw [unop_ev_single]
      simp only [heval, ← smul_eq_mul, ← map_smul] at hrel
      exact congrFun (sum_eval_eq_zero v.linearIndependent (fun k => a k • b j) hrel.symm) i
    have hk (i : κ) (t : S) : a i • t = 0 := by
      rw [← b.sum_repr t, Finset.smul_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_comm (a i) (b.repr t j), hkill, smul_zero]
    obtain ⟨x, rfl⟩ := π_surj q
    rw [hcoeff, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_smul, hk]
  have hK : K ≠ ⊥ := by
    intro hbot
    have hfa : FaithfulSMul Rᵐᵒᵖ Q := by
      refine ⟨fun {a c} h => sub_eq_zero.mp ?_⟩
      have hc : (a - c).unop ∈ K := fun q => by rw [op_unop, sub_smul, h, sub_self]
      rw [hbot, Submodule.mem_bot] at hc
      exact unop_injective (hc.trans unop_zero.symm)
    have hfin : Module.Finite Rᵐᵒᵖ Q := Module.Finite.of_surjective π π_surj
    obtain ⟨n, f, hf⟩ := hfpf Q hfin hfa
    obtain ⟨x, hx⟩ := hf 1
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    apply hs
    have h := congrArg (fun z : Rᵐᵒᵖ => z.unop • s) hx
    rw [unop_one, one_smul, ← Finset.univ_sum_single x, map_sum, Finset.unop_sum,
      Finset.sum_smul] at h
    exact h.symm.trans (Finset.sum_eq_zero fun i _ =>
      hann (f.comp (LinearMap.single Rᵐᵒᵖ (φ := fun _ => Q) i)) (x i) s)
  have hvector (z : R) (hz : z ∈ K) (i : κ) : Pi.single i (op z) ∈ G := by
    have hq : op z • π (Pi.single i 1) = 0 := hz _
    change π (op z • Pi.single i 1) = 0 at hq
    rw [← Pi.single_smul, smul_eq_mul, mul_one] at hq
    exact (Submodule.Quotient.mk_eq_zero G).mp hq
  have hKH : K ≤ isotypicComponent R R S := by
    intro z hz
    let i : κ := Classical.choice inferInstance
    obtain ⟨f, _, hf⟩ := hvector z hz i
    have he := congrFun hf i
    change ev (⇑b) (f i) = (Pi.single i (op z) : κ → Rᵐᵒᵖ) i at he
    rw [show (Pi.single i (op z) : κ → Rᵐᵒᵖ) i = op z by simp] at he
    rw [← unop_op z, ← he]
    exact ev_mem_isotypic _ _
  let : IsSemisimpleModule R K :=
    IsSemisimpleModule.of_injective _ (Submodule.inclusion_injective hKH)
  obtain ⟨U, hUK, hU⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le K).resolve_left hK
  let : IsSimpleModule R U := hU
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R R S) U (hUK.trans hKH)
  let W := homInto S K
  have hW : W ≠ ⊥ := by
    intro h
    have hm : U.subtype.comp e.symm.toLinearMap ∈ W := fun x => hUK (e.symm x).property
    rw [h, Submodule.mem_bot] at hm
    have hinj : Function.Injective (U.subtype.comp e.symm.toLinearMap) :=
      (U.subtype_injective : Function.Injective U.subtype).comp e.symm.injective
    exact LinearMap.ne_zero_of_injective hinj hm
  refine ⟨W, hW, fun r f hf s => by rw [rmul_apply]; exact hKrc _ (hf s) r, ?_⟩
  intro w
  have hmem : (fun i => op ((w i : Hom S) (b j₀))) ∈ G := by
    rw [← Finset.univ_sum_single (fun i => op ((w i : Hom S) (b j₀)))]
    exact Submodule.sum_mem _ fun i _ => hvector _ ((w i).property _) _
  obtain ⟨f, hf, he⟩ := hmem
  have hev (i : κ) : f i = Finsupp.single j₀ (w i : Hom S) :=
    ev_injective b ((congrFun he i).trans (unop_injective (by rw [unop_op, unop_ev_single])))
  let Y : Submodule Rᵐᵒᵖ (κ → Hom S) := Submodule.span _ {⇑v}
  have hproj (g : κ → (ι →₀ Hom S)) (hg : g ∈ G₀) :
      (fun i => g i j₀) ∈ Y := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      by_cases hj : j = j₀
      · subst j
        have hv : (⇑v : κ → Hom S) ∈ Y := Submodule.mem_span_singleton_self _
        simpa only [row, Finsupp.single_eq_same] using hv
      · have hz : (fun i => row j i j₀) = 0 := by
          funext i
          exact Finsupp.single_eq_of_ne (Ne.symm hj)
        rw [hz]
        exact Y.zero_mem
    | zero => exact Y.zero_mem
    | add x y _ _ hx hy => exact Y.add_mem hx hy
    | smul a x _ hx => exact Y.smul_mem a hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hproj f hf)
  refine ⟨r.unop, fun i => ?_⟩
  have hi := congrFun hr i
  change rmul S r.unop (v i) = f i j₀ at hi
  simpa only [hev, Finsupp.single_eq_same] using hi

end DartLean.CrossedFPFMin

namespace DartLean

open Module MulOpposite FPFSocle CrossedFPFMin

universe u

variable {R : Type u} [Ring R]

private theorem action_image_full [IsBezout R] {D L : Type u} [DivisionRing D] [AddCommGroup L]
    [Module D L] [Module.Finite D L] (ρ : R →+* (Module.End D L)ᵐᵒᵖ)
    (W : Submodule D L) (hW : W ≠ ⊥)
    (hinv : ∀ r x, x ∈ W → (ρ r).unop x ∈ W)
    (hInto : ∀ f : Module.End D L, LinearMap.range f ≤ W → ∃ r : R, (ρ r).unop = f) :
    ∀ f : Module.End D L, ∃ r : R, (ρ r).unop = f := by
  classical
  suffices hWt : W = ⊤ by
    intro f
    exact hInto f (hWt ▸ le_top)
  let A₀ := Module.End D L
  let A : Subring A₀ᵐᵒᵖ := ρ.range
  let : IsDedekindFiniteMonoid A₀ := ⟨fun {a b} h => by
    have hh (x : L) : a (b x) = x := LinearMap.congr_fun h x
    have hi : Function.Injective a := LinearMap.injective_iff_surjective.mpr (fun x => ⟨b x, hh x⟩)
    exact LinearMap.ext fun x => hi (hh (a x))⟩
  let : IsDedekindFiniteMonoid A₀ᵐᵒᵖ := ⟨fun {a b} h =>
    unop_injective (IsDedekindFiniteMonoid.mul_eq_one_symm (congrArg unop h))⟩
  let : IsDedekindFiniteMonoid A := IsDedekindFiniteMonoid.of_injective A.subtype A.subtype_injective
  let : IsBezout A := IsBezout.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hInv (r : A) (x : L) (hx : x ∈ W) : r.val.unop x ∈ W := by
    obtain ⟨a, ha⟩ := r.property
    rw [← ha]
    exact hinv a x hx
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let p : Module.End D L := W.projection C hC
  have hp (x : L) : p x ∈ W := (W.projectionOnto C hC x).property
  have hfix (x : L) (hx : x ∈ W) : p x = x := Submodule.projection_apply_left hC ⟨x, hx⟩
  obtain ⟨q, hq⟩ := hInto p (fun _ ⟨x, hx⟩ => hx ▸ hp x)
  let e : A := ⟨op p, ⟨q, (op_unop _).symm.trans (congrArg op hq)⟩⟩
  have he : IsIdempotentElem e := by
    apply Subtype.ext
    apply unop_injective
    exact LinearMap.ext fun x => hfix _ (hp x)
  have he_r (r : A) : e * r * (1 - e) = 0 := by
    apply Subtype.ext
    apply unop_injective
    apply LinearMap.ext
    intro x
    change r.val.unop (p x) - p (r.val.unop (p x)) = 0
    rw [hfix _ (hInv r _ (hp x)), sub_self]
  have hr_e (r : A) : (1 - e) * r * e = 0 := by
    simpa only [sub_sub_cancel] using
      BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite he.one_sub
        (fun a => by rw [sub_sub_cancel, he_r]; exact zero_mem _) r
  by_contra hWtop
  obtain ⟨x, _, hxW⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hWtop)
  have hx0 : x - p x ≠ 0 := fun h => hxW ((sub_eq_zero.mp h).symm ▸ hp x)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero D hx0
  let g : A₀ := φ.smulRight ((φ (x - p x))⁻¹ • w)
  have hg (x : L) : g x ∈ W := W.smul_mem _ (W.smul_mem _ hw)
  obtain ⟨r, hr⟩ := hInto g (fun _ ⟨y, hy⟩ => hy ▸ hg y)
  let a : A := ⟨op g, ⟨r, (op_unop _).symm.trans (congrArg op hr)⟩⟩
  have hz := congrArg (fun z : A => z.val.unop x) (hr_e a)
  change p (g (x - p x)) = 0 at hz
  rw [hfix _ (hg _)] at hz
  change φ (x - p x) • ((φ (x - p x))⁻¹ • w) = 0 at hz
  rw [← mul_smul, mul_inv_cancel₀ hφ, one_smul] at hz
  exact hw0 hz

private theorem action_surjective [IsBezout R] (hfpf : P_79.right R) (S : Ideal R)
    [IsSimpleModule R S] : ∀ f : Module.End (Schur S)ᵐᵒᵖ (Hom S), ∃ r : R, rmul S r = f := by
  classical
  let : Module.Finite (Schur S) S := finite_simple_over_schur hfpf
  let : Module.Finite (Schur S)ᵐᵒᵖ (Hom S) := finite_hom_over_schur
  let D := (Schur S)ᵐᵒᵖ
  let L := Hom S
  let κ := Module.Free.ChooseBasisIndex D L
  let v := Module.Free.chooseBasis D L
  let : Fintype κ := Fintype.ofFinite κ
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  have hsub : S.subtype ≠ 0 := LinearMap.ne_zero_of_injective S.subtype_injective
  let : Nontrivial L := ⟨⟨S.subtype, 0, hsub⟩⟩
  let : Nonempty κ := v.index_nonempty
  obtain ⟨W, hW, hinv, hact⟩ := exists_subspace_with_action hfpf v
  have hInto (f : Module.End D L) (hf : LinearMap.range f ≤ W) : ∃ r : R, rmul S r = f := by
    obtain ⟨r, hr⟩ := hact (fun i => ⟨f (v i), hf ⟨v i, rfl⟩⟩)
    exact ⟨r, v.ext hr⟩
  let ρ : R →+* (Module.End D L)ᵐᵒᵖ := (rightAction S).op.comp (RingEquiv.opOp R).toRingHom
  exact action_image_full ρ W hW hinv hInto

/-- Left Bézout right FPF rings are left mininjective. -/
@[dart_ring_theorem]
theorem T_102169 : P_67.left R ∧ P_79.right R → P_179.left R := by
  rintro ⟨hb, hfpf⟩ S hS f
  let : IsBezout R := hb
  let : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  let : DivisionRing (Schur S) := Module.End.instDivisionRing
  have hsub (g : Hom S) : ∃ a : Module.End (Schur S)ᵐᵒᵖ (Hom S), a S.subtype = g := by
    have hne : (S.subtype : Hom S) ≠ 0 := LinearMap.ne_zero_of_injective S.subtype_injective
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (Schur S)ᵐᵒᵖ hne
    refine ⟨φ.smulRight ((φ S.subtype)⁻¹ • g), ?_⟩
    change φ S.subtype • ((φ S.subtype)⁻¹ • g) = g
    rw [← mul_smul, mul_inv_cancel₀ hφ, one_smul]
  obtain ⟨a, ha⟩ := hsub f
  obtain ⟨r, hr⟩ := action_surjective hfpf S a
  exact ⟨LinearMap.mulRight R r, fun x hx => by
    change x * r = f ⟨x, hx⟩
    simpa [rmul_apply, ha] using
      LinearMap.congr_fun (LinearMap.congr_fun hr S.subtype) ⟨x, hx⟩⟩

/-- Right Bézout left FPF rings are right mininjective. -/
theorem T_102169_mirror : P_67.right R ∧ P_79.left R → P_179.right R :=
  fun ⟨hb, hfpf⟩ => T_102169 (R := Rᵐᵒᵖ) ⟨hb, (RingProperty.left_iff_right_op R).mp hfpf⟩

end DartLean
