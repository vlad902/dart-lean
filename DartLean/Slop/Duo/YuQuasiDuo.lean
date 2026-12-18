module

public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingTheorems.T_386
public import Mathlib.Algebra.Colimit.Module

@[expose] public section

universe u

namespace DartLean

/-! # Yu's quasi-duo max rings

H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. **37** (1995), 21–31.

* `isNilpotent_mem_maximal_of_P_96_left` / `isReduced_quotient_jacobson_of_P_96_left` — Lemma 2.3 /
  Corollary 2.4 (left quasi-duo: nilpotents lie in `J(R)`, so `R ⧸ J(R)` is reduced);
* `P_96_left_of_surjective` — left quasi-duo passes to surjective images;
* `exists_mul_eq_one_of_P_96_left_of_P_148_left` — **Lemma 3.1** (left quasi-duo left max ring:
  a non-right-zero-divisor has a left inverse), via the direct limit
  `R ⧸ Rx → R ⧸ Rx² → ⋯` (maps `[r] ↦ [r x]`), which has no maximal submodule, hence is `0`;
* `isVonNeumannRegular_of_P_96_left_of_P_148_left` — **Lemma 3.2** (reduced left quasi-duo left
  max ring is von Neumann regular);
* `P_31_and_P_97_left_iff_P_148_left` — **Theorem 4.4 (3) ⟺ (4)**. -/

namespace YuQD

variable {R : Type u} [Ring R]

/-! ## Reduced-ring calculus -/

/-! ## Quasi-duo basics -/

/-- Yu, Lemma 2.3 (elementwise): under left quasi-duo, a nilpotent element lies in every maximal
left ideal. -/
theorem isNilpotent_mem_maximal_of_P_96_left (hqd : P_96.left R) {x : R} (hx : IsNilpotent x)
    (M : Ideal R) (hM : M.IsMaximal) : x ∈ M := by
  obtain ⟨n, hn⟩ := hx
  by_contra hxM
  have htop : M ⊔ Ideal.span {x} = ⊤ := by
    by_contra hcon
    exact hxM (hM.eq_of_le hcon le_sup_left ▸
      (le_sup_right : Ideal.span {x} ≤ M ⊔ Ideal.span {x}) (Ideal.mem_span_singleton_self x))
  have h1 : (1 : R) ∈ M ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, y, hy, hsum⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  -- `x ^ (k+1) ∈ M → x ^ k ∈ M`
  have step : ∀ k, x ^ (k + 1) ∈ M → x ^ k ∈ M := by
    intro k hk
    have : x ^ k = m * x ^ k + c * x ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, ← add_mul, hsum, one_mul]
    rw [this]
    exact M.add_mem (hqd M hM m hm _) (M.mul_mem_left c hk)
  have : ∀ k, x ^ (n - k) ∈ M := by
    intro k
    induction k with
    | zero => simp [hn]
    | succ k ih =>
      rcases Nat.lt_or_ge k n with hk | hk
      · exact step _ (by rwa [show n - (k + 1) + 1 = n - k by omega])
      · rwa [show n - (k + 1) = n - k by omega]
  have h0 := this n
  simp only [Nat.sub_self, pow_zero] at h0
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h0)

/-- Yu, Lemma 2.3: under left quasi-duo every nilpotent lies in `J(R)`. -/
theorem isNilpotent_mem_jacobson_of_P_96_left (hqd : P_96.left R) {x : R} (hx : IsNilpotent x) :
    x ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  exact fun M hM => isNilpotent_mem_maximal_of_P_96_left hqd hx M hM

/-- Yu, Corollary 2.4 (left): left quasi-duo with `J(R) = 0` is reduced. -/
theorem isReduced_of_P_96_left (hqd : P_96.left R) (hJ : Ring.jacobson R = ⊥) : IsReduced R :=
  ⟨fun x hx => by
    have := isNilpotent_mem_jacobson_of_P_96_left hqd hx
    rwa [hJ, Submodule.mem_bot] at this⟩

/-- Yu, Corollary 2.4 applied to `R ⧸ J(R)`: a left quasi-duo ring has reduced `R ⧸ J(R)`. -/
theorem isReduced_quotient_jacobson_of_P_96_left (hqd : P_96.left R) :
    IsReduced (R ⧸ Ring.jacobson R) :=
  DartLean.DuoDistributive.isReduced_of_sq (sq_eq_zero_of_quasiDuo hqd)

/-- Left quasi-duo passes to surjective images. -/
theorem P_96_left_of_surjective {S : Type*} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (hqd : P_96.left R) : P_96.left S := by
  intro M hM x hx r
  have : (M.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf r
  have := hqd _ this a (by simpa using hx) b
  simpa using this

/-- In a left quasi-duo ring, the annihilator of a nonzero element of a simple module kills the
whole module (it is a maximal left ideal, hence two-sided). -/
theorem smul_eq_zero_of_P_96_left (hqd : P_96.left R) {Q : Type*} [AddCommGroup Q] [Module R Q]
    [IsSimpleModule R Q] {q : Q} (hq : q ≠ 0) {x : R} (hx : x • q = 0) (q' : Q) :
    x • q' = 0 := by
  have hmax := IsSimpleModule.ker_toSpanSingleton_isMaximal R hq
  obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hq q'
  have hxk : x ∈ LinearMap.ker (LinearMap.toSpanSingleton R Q q) := by simpa using hx
  have := hqd _ hmax x hxk r
  simpa [mul_smul] using this

/-- Coatom form of `smul_eq_zero_of_P_96_left`: if `x • q ∈ N` for some `q ∉ N`, `N` a maximal
submodule, then `x • M ⊆ N`. -/
theorem smul_mem_of_isCoatom (hqd : P_96.left R) {M : Type*} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (hN : IsCoatom N) {q : M} (hq : q ∉ N) {x : R} (hx : x • q ∈ N)
    (q' : M) : x • q' ∈ N := by
  have : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have hq0 : (Submodule.Quotient.mk q : M ⧸ N) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  have hx0 : x • (Submodule.Quotient.mk q : M ⧸ N) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hx
  have := smul_eq_zero_of_P_96_left hqd hq0 hx0 (Submodule.Quotient.mk q')
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

/-! ## Yu, Lemma 3.1 -/

section Lemma31

variable (x : R)

/-- The `n`-th term `R ⧸ R x^(n+1)` of the direct system. -/
abbrev G (n : ℕ) : Type u := R ⧸ (Ideal.span {x ^ (n + 1)} : Ideal R)

/-- The transition maps `[r] ↦ [r x^(j-i)]`. -/
noncomputable def trans (i j : ℕ) (h : i ≤ j) : G x i →ₗ[R] G x j :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton R R (x ^ (j - i))) (by
    intro r hr
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    refine Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, ← pow_add]
    congr 2
    omega)

theorem trans_mk (i j : ℕ) (h : i ≤ j) (r : R) :
    trans x i j h (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * x ^ (j - i)) := rfl

instance : DirectedSystem (G x) (fun i j h => trans x i j h) where
  map_self i y := by
    induction y using Submodule.Quotient.induction_on
    simp [trans_mk]
  map_map k j i hij hjk y := by
    induction y using Submodule.Quotient.induction_on
    simp only [trans_mk, mul_assoc, ← pow_add]
    congr 3
    omega

/-- The direct limit `T = lim R ⧸ R x^(n+1)`. -/
abbrev T : Type u := Module.DirectLimit (G x) (fun i j h => trans x i j h)

/-- `g n` = image of `[1] ∈ R ⧸ R x^(n+1)`. -/
noncomputable def g (n : ℕ) : T x := Module.DirectLimit.of R ℕ (G x) _ n (Submodule.Quotient.mk 1)

theorem x_smul_g_succ (n : ℕ) : x • g x (n + 1) = g x n := by
  rw [g, g, ← Module.DirectLimit.of_f (hij := Nat.le_succ n), ← map_smul, trans_mk]
  congr 1
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  simp

theorem x_smul_g_zero : x • g x 0 = 0 := by
  rw [g, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨1, by simp⟩), map_zero]

theorem of_mk_eq (n : ℕ) (r : R) :
    Module.DirectLimit.of R ℕ (G x) _ n (Submodule.Quotient.mk r) = r • g x n := by
  rw [g, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- Under left quasi-duo, `T` has no maximal submodule. -/
theorem not_isCoatom (hqd : P_96.left R) (N : Submodule R (T x)) : ¬ IsCoatom N := by
  intro hN
  have hex : ∃ n, g x n ∉ N := by
    by_contra! hall
    apply hN.1
    rw [eq_top_iff]
    intro z _
    induction z using Module.DirectLimit.induction_on with
    | ih n y =>
      induction y using Submodule.Quotient.induction_on with
      | H r => rw [of_mk_eq]; exact N.smul_mem r (hall n)
  classical
  let k := Nat.find hex
  have hk : g x k ∉ N := Nat.find_spec hex
  have hxk : x • g x k ∈ N := by
    rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hs
    · rw [h0, x_smul_g_zero]; exact N.zero_mem
    · have := Nat.find_min hex (show k.pred < k by omega)
      rw [not_not] at this
      rwa [hs, x_smul_g_succ]
  have := smul_mem_of_isCoatom hqd hN hk hxk (g x (k + 1))
  rw [x_smul_g_succ] at this
  exact hk this

/-- **Yu, Lemma 3.1.** In a left quasi-duo left max ring, an element `x` that is not a right zero
divisor (`r * x = 0 → r = 0`) has a left inverse. -/
theorem exists_mul_eq_one_of_P_96_left_of_P_148_left (hqd : P_96.left R) (hmax : P_148.left R)
    (hx : ∀ r : R, r * x = 0 → r = 0) : ∃ s : R, s * x = 1 := by
  have hsub : Subsingleton (T x) := by
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    obtain ⟨N, hN⟩ := hmax (T x) hnt
    exact not_isCoatom x hqd N hN
  have h0 : g x 0 = 0 := Subsingleton.elim _ _
  obtain ⟨j, _, hj⟩ := Module.DirectLimit.of.zero_exact h0
  rw [trans_mk, Submodule.Quotient.mk_eq_zero, one_mul, Nat.sub_zero] at hj
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hj
  refine ⟨s, ?_⟩
  -- `(1 - s x) x^j = 0`, cancel `x` `j` times
  have hpow : ∀ i, ∀ r : R, r * x ^ i = 0 → r = 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro r hr; exact ih r (hx _ (by rwa [mul_assoc, ← pow_succ]))
  have := hpow j (1 - s * x) (by rw [sub_mul, one_mul, mul_assoc, ← pow_succ', hs, sub_self])
  exact (sub_eq_zero.mp this).symm

end Lemma31

/-! ## Yu, Lemma 3.2 -/

/-- The left annihilator `l(a)` of `a`. -/
noncomputable def lann (a : R) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R a)

theorem mem_lann {a r : R} : r ∈ lann a ↔ r * a = 0 := by simp [lann]

instance [IsReduced R] (a : R) : (lann a).IsTwoSided :=
  ⟨fun {_} t hr => mem_lann.mpr (DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero (mem_lann.mp hr) t)⟩

/-- **Yu, Lemma 3.2.** A reduced left quasi-duo left max ring is von Neumann regular. (Yu assumes
`J(R) = 0`, which only serves to make the ring reduced, Corollary 2.4.) -/
theorem isVonNeumannRegular_of_P_96_left_of_P_148_left [IsReduced R] (hqd : P_96.left R)
    (hmax : P_148.left R) : IsVonNeumannRegular R := by
  intro a
  let S := R ⧸ lann a
  let π : R →+* S := Ideal.Quotient.mk (lann a)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hqdS : P_96.left S := P_96_left_of_surjective π hπ hqd
  have hmaxS : P_148.left S := MarkovMaxPI.P_148_left_of_surjective π hπ hmax
  have hreg : ∀ r : S, r * π a = 0 → r = 0 := by
    intro r hr
    obtain ⟨r, rfl⟩ := hπ r
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_lann] at hr
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_lann]
    -- `u = r a` satisfies `u a = 0`, hence `u * u = (u r) a = 0`
    have hu : r * a * r * a = 0 := DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero hr r
    exact IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_assoc]; exact hu⟩
  obtain ⟨s, hs⟩ := exists_mul_eq_one_of_P_96_left_of_P_148_left (π a) hqdS hmaxS hreg
  obtain ⟨s, rfl⟩ := hπ s
  rw [← map_mul, ← map_one π, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    mem_lann] at hs
  have := DartLean.IsReduced.mul_eq_zero_comm ‹_› hs
  refine ⟨s, ?_⟩
  rw [mul_sub, mul_one, sub_eq_zero] at this
  rw [mul_assoc]; exact this.symm

/-! ## Yu, Theorem 4.4 -/

/-- Yu, Theorem 4.4 (4) ⟹ (3) (regular part): a left quasi-duo left max ring is top regular. -/
theorem P_31_of_P_96_left_of_P_148_left (hqd : P_96.left R) (hmax : P_148.left R) : P_31 R := by
  have := isReduced_quotient_jacobson_of_P_96_left hqd
  exact isVonNeumannRegular_of_P_96_left_of_P_148_left
    (P_96_left_of_surjective _ Ideal.Quotient.mk_surjective hqd)
    (MarkovMaxPI.P_148_left_of_surjective _ Ideal.Quotient.mk_surjective hmax)

/-- Yu, Theorem 4.4 (3) ⟹ (4): a left quasi-duo top regular ring with left T-nilpotent radical
is a left max ring (`R ⧸ J` is strongly regular, hence a V-ring, hence max; then Koifman). -/
theorem P_148_left_of_P_96_left_of_P_31 (hqd : P_96.left R) (htop : P_31 R)
    (hT : P_97.left R) : P_148.left R := by
  have hsr : P_12 (R ⧸ Ring.jacobson R) :=
    ⟨htop, isReduced_quotient_jacobson_of_P_96_left hqd⟩
  exact MarkovMaxPI.P_148_left_of_quotient_jacobson (T_386 hsr).1 hT

/-- **Yu, Theorem 4.4 (3) ⟺ (4).** For a left quasi-duo ring: `R ⧸ J(R)` von Neumann regular and
`J(R)` left T-nilpotent iff every nonzero left module has a maximal submodule. -/
theorem P_31_and_P_97_left_iff_P_148_left (hqd : P_96.left R) :
    P_31 R ∧ P_97.left R ↔ P_148.left R :=
  ⟨fun h => P_148_left_of_P_96_left_of_P_31 hqd h.1 h.2,
    fun h => ⟨P_31_of_P_96_left_of_P_148_left hqd h, T_388_mirror h⟩⟩

open MulOpposite in
/-- If the Jacobson quotient is regular, a finite family in a maximal right ideal
has a common left annihilator modulo the Jacobson radical outside that maximal ideal. -/
theorem exists_mul_mem_jacobson_of_P_31 (hqd : P_96.left R) (h31 : P_31 R)
    {M : Ideal Rᵐᵒᵖ} (hM : M.IsMaximal) (F : Finset R)
    (hF : ∀ b ∈ F, op b ∈ M) :
    ∃ a : R, op a ∉ M ∧ ∀ b ∈ F, a * b ∈ Ring.jacobson R := by
  classical
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hred : IsReduced (R ⧸ Ring.jacobson R) :=
    YuQD.isReduced_quotient_jacobson_of_P_96_left hqd
  induction F using Finset.induction_on with
  | empty => exact ⟨1, fun h => hM.ne_top (M.eq_top_of_isUnit_mem h isUnit_one), by simp⟩
  | @insert b F hb ih =>
    obtain ⟨a, ha, haF⟩ := ih (fun c hc => hF c (Finset.mem_insert_of_mem hc))
    obtain ⟨q, hq⟩ := h31 (π b)
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective q
    let d := b * v
    have hdb : π d * π b = π b := by rw [show π d = π b * π v from map_mul _ _ _]; exact hq.symm
    have hd : π d * π d = π d := by
      calc
        π d * π d = π d * (π b * π v) := by rw [map_mul π b v]
        _ = π d * π b * π v := (mul_assoc _ _ _).symm
        _ = π d := by rw [hdb, map_mul π b v]
    have hdM : op d ∈ M := M.mul_mem_left (op v) (hF b (Finset.mem_insert_self _ _))
    refine ⟨(1 - d) * a, ?_, ?_⟩
    · intro h
      have h' : op (d * a) ∈ M := M.mul_mem_left (op a) hdM
      have hsum : (1 - d) * a + d * a = a := by noncomm_ring
      exact ha (by simpa only [← op_add, hsum] using M.add_mem h h')
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [show (1 - d) * a * c = a * c - d * a * c by noncomm_ring]
        rw [map_sub, map_mul, map_mul, map_mul,
          IsIdempotentElem.mul_comm_of_isReduced hd (π a), mul_assoc, hdb, sub_self]
      · rw [mul_assoc]
        exact (Ring.jacobson R).mul_mem_left _ (haF c hc)


end YuQD

end DartLean
