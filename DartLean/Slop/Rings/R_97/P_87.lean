module

public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.Rings.R_97.PuninskiTriangular
public import DartLean.Slop.Rings.R_54.Def
public import TauCeti.RingTheory.CohenMacaulay.Ring

@[expose] public section

namespace DartLean

open Triangular MulOpposite R_97 NCColonCoherence

/-! # `R_97` is coherent on both sides (`PROP_000087`)

By the noncommutative colon criterion (`NCColonCoherence.coherent_of_fg_lcolon`) it suffices that
the colon `(L : x) = {r | r x ∈ L}` of a finitely generated one-sided ideal is finitely
generated.  For `R_97 = [[ℤ_(2), ℤ(2^∞)], [0, ℤ₂]]` the finitely generated left ideals are
exactly the *good* ones (`R_97.Good`): those containing an element with a nonzero `(2,2)` entry
(then `[[0, ℤ(2^∞)], [0, 0]] ⊆ L` and three elements generate), and those whose `(1,2)` entries are
killed by a common power of `2` (then the off-diagonal part is a submodule of the finite cyclic
`ℤ_(2)`-module `N_J`, finitely generated as `ℤ_(2)` is Noetherian).  Goodness passes to colons:
a colon contains `[[0,0],[0,1]]` when `x` has zero `(2,2)` entry, `[[0,0],[0,v]]` when `L` has
a nonzero `(2,2)` entry `v`, and otherwise inherits a bound, shifted by the `2`-adic valuation of
`x₂₂`.  The right side is the mirror image, with the roles of the diagonal entries exchanged. -/

namespace R_97

/-- A nonzero element of `ℤ₂` is a unit times a power of `2`. -/
theorem padic_eq_unit_mul_two_pow {c : ℤ_[2]} (hc : c ≠ 0) : ∃ (v : ℕ) (u : ℤ_[2]ˣ),
    c = u * 2 ^ v := by
  have hirr : Irreducible (2 : ℤ_[2]) := by
    have := PadicInt.irreducible_p (p := 2)
    rwa [show ((2 : ℕ) : ℤ_[2]) = 2 by norm_cast] at this
  obtain ⟨v, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hirr
  exact ⟨v, u, h⟩

/-- Cancelling a nonzero `ℤ_(2)`-scalar costs a bounded number of powers of `2`. -/
theorem bound_cancel_r69 {c : R_69} (hc : c ≠ 0) : ∃ v : ℕ, ∀ (K : ℕ) (y : Zpinf),
    ((2 : ℤ_[2]) ^ K) • c • y = 0 → ((2 : ℤ_[2]) ^ (K + v)) • y = 0 := by
  obtain ⟨v, u, rfl⟩ := DartLean.R_54.exists_unit_mul_two_pow hc
  refine ⟨v, fun K y h => ?_⟩
  rw [mul_smul, r69_two_pow_smul, ← r69_smul_comm] at h
  rw [pow_add, mul_smul]
  exact Zpinf.eq_zero_of_isUnit_smul u.isUnit h

/-- Cancelling a nonzero `ℤ₂`-scalar costs a bounded number of powers of `2`. -/
theorem bound_cancel_padic {c : ℤ_[2]} (hc : c ≠ 0) : ∃ v : ℕ, ∀ (K : ℕ) (y : Zpinf),
    ((2 : ℤ_[2]) ^ K) • c • y = 0 → ((2 : ℤ_[2]) ^ (K + v)) • y = 0 := by
  obtain ⟨v, u, rfl⟩ := padic_eq_unit_mul_two_pow hc
  refine ⟨v, fun K y h => ?_⟩
  rw [mul_smul, smul_comm ((2 : ℤ_[2]) ^ K) (u : ℤ_[2])] at h
  have := congrArg (fun z => (↑u⁻¹ : ℤ_[2]) • z) h
  rwa [smul_zero, smul_smul, Units.inv_mul, one_smul, ← mul_smul, ← pow_add] at this

/-- A finite set of elements of `ℤ(2^∞)` is killed by a common power of `2`. -/
theorem exists_bound_finset {ι : Type*} (S : Finset ι) (g : ι → Zpinf) :
    ∃ J : ℕ, ∀ s ∈ S, ((2 : ℤ_[2]) ^ J) • g s = 0 := by
  choose k hk using fun s => Zpinf.exists_two_pow_smul_eq_zero (g s)
  exact ⟨S.sup k, fun s hs => Zpinf.two_pow_smul_eq_zero_of_le (hk s) (Finset.le_sup hs)⟩

/-- `2^J`-torsion is the `ℤ_(2)`-span of `1/2^J`. -/
theorem mem_span_gen_of_bounded {J : ℕ} {n : Zpinf} (h : ((2 : ℤ_[2]) ^ J) • n = 0) :
    n ∈ Submodule.span R_69 {Zpinf.gen J} := by
  obtain ⟨d, rfl⟩ := Zpinf.exists_smul_gen_eq_of_two_pow_smul_eq_zero h
  obtain ⟨m, hm⟩ := Zpinf.exists_intCast_smul_eq d (Zpinf.gen J)
  rw [Submodule.mem_span_singleton]
  exact ⟨(m : R_69), by rw [Zpinf.r69_smul_def, map_intCast, hm]⟩

/-! ### Left ideals -/

/-- A *good* left ideal: it has an element with nonzero `(2,2)` entry, or its `(1,2)` entries are
killed by a common power of `2`. -/
def Good (L : Ideal R_97) : Prop :=
  (∃ x ∈ L, entB x ≠ 0) ∨ ∃ J : ℕ, ∀ y ∈ L, ((2 : ℤ_[2]) ^ J) • entN y = 0

theorem good_of_fg {L : Ideal R_97} (hL : L.FG) : Good L := by
  by_cases h : ∃ x ∈ L, entB x ≠ 0
  · exact Or.inl h
  push Not at h
  right
  obtain ⟨S, rfl⟩ := hL
  obtain ⟨J, hJ⟩ := exists_bound_finset S entN
  refine ⟨J, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx => exact hJ x hx
  | zero => simp
  | add x y _ _ hx hy => rw [entN_add97, smul_add, hx, hy, add_zero]
  | smul a x hxs hx =>
    rw [smul_eq_mul, entN_mul97, h x hxs, zero_smul, add_zero, ← r69_smul_comm, hx, smul_zero]

theorem fg_of_good {L : Ideal R_97} (hL : Good L) : L.FG := by
  classical
  -- the `(1,1)` entries, the `(2,2)` entries and the off-diagonal part of `L`
  let IA : Ideal R_69 :=
    { carrier := {c | ∃ n, M c 0 n ∈ L}
      add_mem' := fun ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n + n', by
        have := L.add_mem hn hn'; rwa [M_add_M, add_zero] at this⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c a ⟨n, hn⟩ => ⟨c • n, by
        have := L.mul_mem_left (M c 0 0) hn
        rwa [M_mul_M, mul_zero, smul_zero, add_zero] at this⟩ }
  let V : Ideal ℤ_[2] :=
    { carrier := {b | M 0 b 0 ∈ L}
      add_mem' := fun hb hb' => by
        have := L.add_mem hb hb'; rwa [M_add_M, add_zero, add_zero] at this
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        have := L.mul_mem_left (M 0 c 0) hb
        rwa [M_mul_M, mul_zero, smul_zero, smul_zero, add_zero] at this }
  have hIA : ∀ y ∈ L, entA y ∈ IA := fun y hy => ⟨entN y, by
    have := L.mul_mem_left (M 1 0 0) hy
    rw [eq_M y, M_mul_M] at this
    simpa using this⟩
  have hV : ∀ y ∈ L, entB y ∈ V := fun y hy => by
    change M 0 (entB y) 0 ∈ L
    have := L.mul_mem_left (M 0 1 0) hy
    rw [eq_M y, M_mul_M] at this
    simpa using this
  obtain ⟨a₀, ha₀⟩ := Submodule.IsPrincipal.principal IA
  obtain ⟨n₀, hn₀⟩ : a₀ ∈ IA := by rw [ha₀]; exact Submodule.mem_span_singleton_self a₀
  obtain ⟨v₀, hv₀⟩ := Submodule.IsPrincipal.principal V
  have hv₀L : M 0 v₀ 0 ∈ L := by
    change v₀ ∈ V; rw [hv₀]; exact Submodule.mem_span_singleton_self v₀
  -- peel the diagonal off an element of `L`
  have hpeel : ∀ y ∈ L, ∃ (c : R_69) (c' : ℤ_[2]) (m : Zpinf),
      y = M c 0 0 * M a₀ 0 n₀ + M 0 c' 0 * M 0 v₀ 0 + M 0 0 m ∧ M 0 0 m ∈ L := by
    intro y hy
    have hA := hIA y hy
    rw [ha₀, Submodule.mem_span_singleton] at hA
    obtain ⟨c, hc⟩ := hA
    have hB := hV y hy
    rw [hv₀, Submodule.mem_span_singleton] at hB
    obtain ⟨c', hc'⟩ := hB
    refine ⟨c, c', entN y - c • n₀, ?_, ?_⟩
    · apply ext97
      · simp [M_mul_M, ← hc]
      · simp [M_mul_M, ← hc']
      · simp [M_mul_M]
    · have : M 0 0 (entN y - c • n₀) = y - M c 0 0 * M a₀ 0 n₀ - M 0 c' 0 * M 0 v₀ 0 := by
        rw [eq_M y, M_mul_M, M_mul_M, ← hc, ← hc']
        apply ext97 <;> simp
      rw [this]
      exact L.sub_mem (L.sub_mem hy (L.mul_mem_left _ hn₀)) (L.mul_mem_left _ hv₀L)
  by_cases hB : ∃ x ∈ L, entB x ≠ 0
  · -- a nonzero `(2,2)` entry: three generators
    obtain ⟨x, hx, hxb⟩ := hB
    have hv₀0 : v₀ ≠ 0 := by
      rintro rfl
      have := hV x hx
      rw [hv₀, Submodule.span_singleton_eq_bot.mpr rfl] at this
      exact hxb ((Submodule.mem_bot _).mp this)
    have hL : L = Ideal.span {M a₀ 0 n₀, M 0 v₀ 0} := by
      refine le_antisymm (fun y hy => ?_) ?_
      · obtain ⟨c, c', m, rfl, -⟩ := hpeel y hy
        obtain ⟨m', hm'⟩ := Zpinf.exists_smul_eq hv₀0 m
        have hm : M 0 0 m = M 0 0 m' * M 0 v₀ 0 := by rw [M_mul_M, hm']; simp
        rw [hm]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
          refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_) <;> simp
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact hn₀
        · exact hv₀L
    rw [hL]
    exact Submodule.fg_span (Set.toFinite _)
  · push Not at hB
    obtain ⟨J, hJ⟩ := hL.resolve_left fun ⟨x, hx, hxb⟩ => hxb (hB x hx)
    -- bounded off-diagonal part: finitely many `ℤ_(2)`-generators
    let K₀ : Submodule R_69 Zpinf :=
      { carrier := {n | M 0 0 n ∈ L}
        add_mem' := fun hn hn' => by
          have := L.add_mem hn hn'; rwa [M_add_M, add_zero, add_zero] at this
        zero_mem' := by simp
        smul_mem' := fun c n hn => by
          have := L.mul_mem_left (M c 0 0) hn
          rwa [M_mul_M, mul_zero, mul_zero, smul_zero, add_zero] at this }
    have hK₀ : K₀.FG := Submodule.FG.of_le (Submodule.fg_span_singleton (Zpinf.gen J))
      fun n hn => mem_span_gen_of_bounded (by simpa using hJ _ hn)
    obtain ⟨G, hG⟩ := hK₀
    have key : ∀ m ∈ Submodule.span R_69 (G : Set Zpinf),
        M 0 0 m ∈ Ideal.span (insert (M a₀ 0 n₀) ((fun n => M 0 0 n) '' (G : Set Zpinf))) := by
      intro m hmK
      induction hmK using Submodule.span_induction with
      | mem n hn =>
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)
      | zero => simp
      | add n n' _ _ h h' =>
        have := Ideal.add_mem _ h h'
        rwa [M_add_M, add_zero, add_zero] at this
      | smul c n _ h =>
        have := Ideal.mul_mem_left _ (M c 0 0) h
        rwa [M_mul_M, mul_zero, mul_zero, smul_zero, add_zero] at this
    have hL : L = Ideal.span (insert (M a₀ 0 n₀) ((fun n => M 0 0 n) '' (G : Set Zpinf))) := by
      refine le_antisymm (fun y hy => ?_) ?_
      · obtain ⟨c, c', m, rfl, hm⟩ := hpeel y hy
        have hv₀0 : v₀ = 0 := by
          by_contra h0
          exact h0 (by simpa using hB _ hv₀L)
        subst hv₀0
        have hmK : m ∈ Submodule.span R_69 (G : Set Zpinf) := by rw [hG]; exact hm
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (key m hmK)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · rw [M_mul_M]; simp
      · rw [Ideal.span_le]
        rintro z (rfl | ⟨n, hn, rfl⟩)
        · exact hn₀
        · change n ∈ K₀; rw [← hG]; exact Submodule.subset_span hn
    rw [hL]
    exact Submodule.fg_span ((Set.toFinite _).insert _)

theorem good_lcolon {L : Ideal R_97} (hL : Good L) (x : R_97) : Good (lcolon L x) := by
  by_cases hb : entB x = 0
  · refine Or.inl ⟨M 0 1 0, ?_, by simp⟩
    rw [mem_lcolon, eq_M x, hb, M_mul_M]
    simp
  rcases hL with ⟨w, hw, hwb⟩ | ⟨J, hJ⟩
  · refine Or.inl ⟨M 0 (entB w) 0, ?_, by simpa using hwb⟩
    rw [mem_lcolon]
    have hw' : M 0 (entB w) 0 ∈ L := by
      have := L.mul_mem_left (M 0 1 0) hw
      rw [eq_M w, M_mul_M] at this
      simpa using this
    have := L.mul_mem_left (M 0 (entB x) 0) hw'
    rw [M_mul_M] at this
    rw [eq_M x, M_mul_M]
    simpa [mul_comm] using this
  · obtain ⟨k, hk⟩ := Zpinf.exists_two_pow_smul_eq_zero (entN x)
    obtain ⟨v, hv⟩ := bound_cancel_padic hb
    refine Or.inr ⟨J + k + v, fun r hr => hv _ _ ?_⟩
    have h1 := hJ _ (mem_lcolon.mp hr)
    rw [entN_mul97] at h1
    have h2 : ((2 : ℤ_[2]) ^ (J + k)) • (entA r • entN x + entB x • entN r) = 0 := by
      rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
    have h3 : ((2 : ℤ_[2]) ^ (J + k)) • entA r • entN x = 0 := by
      rw [← r69_smul_comm, Zpinf.two_pow_smul_eq_zero_of_le hk (by omega), smul_zero]
    rwa [smul_add, h3, zero_add] at h2

/-! ### Right ideals (left ideals of `R_97ᵐᵒᵖ`) -/

theorem opmul (x : R_97) (y : R_97ᵐᵒᵖ) : op x * y = op (y.unop * x) := by
  rw [← op_unop y, ← op_mul, unop_op]

/-- A *good* right ideal: it has an element with nonzero `(1,1)` entry, or its `(1,2)` entries
are killed by a common power of `2`. -/
def GoodR (K : Ideal R_97ᵐᵒᵖ) : Prop :=
  (∃ x ∈ K, entA x.unop ≠ 0) ∨ ∃ J : ℕ, ∀ y ∈ K, ((2 : ℤ_[2]) ^ J) • entN y.unop = 0

theorem goodR_of_fg {K : Ideal R_97ᵐᵒᵖ} (hK : K.FG) : GoodR K := by
  by_cases h : ∃ x ∈ K, entA x.unop ≠ 0
  · exact Or.inl h
  push Not at h
  right
  obtain ⟨S, rfl⟩ := hK
  obtain ⟨J, hJ⟩ := exists_bound_finset S fun s => entN s.unop
  refine ⟨J, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx => exact hJ x hx
  | zero => simp
  | add x y _ _ hx hy => rw [unop_add, entN_add97, smul_add, hx, hy, add_zero]
  | smul a x hxs hx =>
    rw [smul_eq_mul, unop_mul, entN_mul97, h x hxs, zero_smul, zero_add, smul_comm, hx,
      smul_zero]

theorem fg_of_goodR {K : Ideal R_97ᵐᵒᵖ} (hK : GoodR K) : K.FG := by
  classical
  let IA : Ideal R_69 :=
    { carrier := {c | op (M c 0 0) ∈ K}
      add_mem' := fun hc hc' => by
        have := K.add_mem hc hc'; rwa [← op_add, M_add_M, add_zero, add_zero] at this
      zero_mem' := by simp
      smul_mem' := fun d c hc => by
        have := K.mul_mem_left (op (M d 0 0)) hc
        rw [opmul, unop_op, M_mul_M, mul_zero, smul_zero, smul_zero, add_zero, mul_comm] at this
        exact this }
  let V : Ideal ℤ_[2] :=
    { carrier := {b | ∃ n, op (M 0 b n) ∈ K}
      add_mem' := fun ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n + n', by
        have := K.add_mem hn hn'; rwa [← op_add, M_add_M, add_zero] at this⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun d b ⟨n, hn⟩ => ⟨d • n, by
        have := K.mul_mem_left (op (M 0 d 0)) hn
        rw [opmul, unop_op, M_mul_M, mul_zero, smul_zero, zero_add, mul_comm] at this
        exact this⟩ }
  have hIA : ∀ y ∈ K, entA y.unop ∈ IA := fun y hy => by
    change op (M (entA y.unop) 0 0) ∈ K
    have := K.mul_mem_left (op (M 1 0 0)) hy
    rw [opmul, eq_M y.unop, M_mul_M] at this
    simpa using this
  have hV : ∀ y ∈ K, entB y.unop ∈ V := fun y hy => ⟨entN y.unop, by
    have := K.mul_mem_left (op (M 0 1 0)) hy
    rw [opmul, eq_M y.unop, M_mul_M] at this
    simpa using this⟩
  obtain ⟨a₀, ha₀⟩ := Submodule.IsPrincipal.principal IA
  have ha₀K : op (M a₀ 0 0) ∈ K := by
    change a₀ ∈ IA; rw [ha₀]; exact Submodule.mem_span_singleton_self a₀
  obtain ⟨v₀, hv₀⟩ := Submodule.IsPrincipal.principal V
  obtain ⟨n₀, hn₀⟩ : v₀ ∈ V := by rw [hv₀]; exact Submodule.mem_span_singleton_self v₀
  have hpeel : ∀ y ∈ K, ∃ (c : R_69) (c' : ℤ_[2]) (m : Zpinf),
      y = op (M c 0 0) * op (M a₀ 0 0) + op (M 0 c' 0) * op (M 0 v₀ n₀) + op (M 0 0 m) ∧
        op (M 0 0 m) ∈ K := by
    intro y hy
    have hA := hIA y hy
    rw [ha₀, Submodule.mem_span_singleton] at hA
    obtain ⟨c, hc⟩ := hA
    have hB := hV y hy
    rw [hv₀, Submodule.mem_span_singleton] at hB
    obtain ⟨c', hc'⟩ := hB
    have hy' : y = op (M c 0 0) * op (M a₀ 0 0) + op (M 0 c' 0) * op (M 0 v₀ n₀) +
        op (M 0 0 (entN y.unop - c' • n₀)) := by
      rw [← op_unop y]
      simp only [unop_op, opmul, ← op_add]
      congr 1
      apply ext97
      · simp [M_mul_M, ← hc, mul_comm]
      · simp [M_mul_M, ← hc', mul_comm]
      · simp [M_mul_M]
    refine ⟨c, c', entN y.unop - c' • n₀, hy', ?_⟩
    have : op (M 0 0 (entN y.unop - c' • n₀)) =
        y - op (M c 0 0) * op (M a₀ 0 0) - op (M 0 c' 0) * op (M 0 v₀ n₀) := by
      conv_rhs => rw [hy']
      abel
    rw [this]
    exact K.sub_mem (K.sub_mem hy (K.mul_mem_left _ ha₀K)) (K.mul_mem_left _ hn₀)
  by_cases hA : ∃ x ∈ K, entA x.unop ≠ 0
  · obtain ⟨x, hx, hxa⟩ := hA
    have ha₀0 : a₀ ≠ 0 := by
      rintro rfl
      have := hIA x hx
      rw [ha₀, Submodule.span_singleton_eq_bot.mpr rfl] at this
      exact hxa ((Submodule.mem_bot _).mp this)
    have hK : K = Ideal.span {op (M a₀ 0 0), op (M 0 v₀ n₀)} := by
      refine le_antisymm (fun y hy => ?_) ?_
      · obtain ⟨c, c', m, rfl, -⟩ := hpeel y hy
        obtain ⟨m', hm'⟩ := Zpinf.exists_r69_smul_eq ha₀0 m
        have hm : op (M 0 0 m) = op (M 0 0 m') * op (M a₀ 0 0) := by
          rw [opmul, unop_op, M_mul_M, hm']; simp
        rw [hm]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
          refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_) <;> simp
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact ha₀K
        · exact hn₀
    rw [hK]
    exact Submodule.fg_span (Set.toFinite _)
  · push Not at hA
    obtain ⟨J, hJ⟩ := hK.resolve_left fun ⟨x, hx, hxa⟩ => hxa (hA x hx)
    let K₀ : Submodule ℤ_[2] Zpinf :=
      { carrier := {n | op (M 0 0 n) ∈ K}
        add_mem' := fun hn hn' => by
          have := K.add_mem hn hn'; rwa [← op_add, M_add_M, add_zero, add_zero] at this
        zero_mem' := by simp
        smul_mem' := fun d n hn => by
          have := K.mul_mem_left (op (M 0 d 0)) hn
          rw [opmul, unop_op, M_mul_M] at this
          simpa using this }
    have hK₀ : K₀.FG := Submodule.FG.of_le (Submodule.fg_span_singleton (Zpinf.gen J))
      fun n hn => by
        obtain ⟨d, rfl⟩ := Zpinf.exists_smul_gen_eq_of_two_pow_smul_eq_zero
          (by simpa using hJ _ hn)
        exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
    obtain ⟨G, hG⟩ := hK₀
    have key : ∀ m ∈ Submodule.span ℤ_[2] (G : Set Zpinf),
        op (M 0 0 m) ∈ Ideal.span (insert (op (M 0 v₀ n₀))
          ((fun n => op (M 0 0 n)) '' (G : Set Zpinf))) := by
      intro m hmK
      induction hmK using Submodule.span_induction with
      | mem n hn =>
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)
      | zero => simp
      | add n n' _ _ h h' =>
        have := Ideal.add_mem _ h h'
        rwa [← op_add, M_add_M, add_zero, add_zero] at this
      | smul c n _ h =>
        have := Ideal.mul_mem_left _ (op (M 0 c 0)) h
        rw [opmul, unop_op, M_mul_M] at this
        simpa using this
    have hK : K = Ideal.span (insert (op (M 0 v₀ n₀))
        ((fun n => op (M 0 0 n)) '' (G : Set Zpinf))) := by
      refine le_antisymm (fun y hy => ?_) ?_
      · obtain ⟨c, c', m, rfl, hm⟩ := hpeel y hy
        have ha₀0 : a₀ = 0 := by simpa using hA _ ha₀K
        subst ha₀0
        have hmK : m ∈ Submodule.span ℤ_[2] (G : Set Zpinf) := by rw [hG]; exact hm
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (key m hmK)
        · rw [opmul, unop_op, M_mul_M]; simp
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · rw [Ideal.span_le]
        rintro z (rfl | ⟨n, hn, rfl⟩)
        · exact hn₀
        · change n ∈ K₀; rw [← hG]; exact Submodule.subset_span hn
    rw [hK]
    exact Submodule.fg_span ((Set.toFinite _).insert _)

theorem goodR_lcolon {K : Ideal R_97ᵐᵒᵖ} (hK : GoodR K) (x : R_97ᵐᵒᵖ) :
    GoodR (lcolon K x) := by
  by_cases ha : entA x.unop = 0
  · refine Or.inl ⟨op (M 1 0 0), ?_, by simp⟩
    rw [mem_lcolon, opmul, eq_M x.unop, ha, M_mul_M]
    simp
  rcases hK with ⟨w, hw, hwa⟩ | ⟨J, hJ⟩
  · refine Or.inl ⟨op (M (entA w.unop) 0 0), ?_, by simpa using hwa⟩
    rw [mem_lcolon]
    have hw' : op (M (entA w.unop) 0 0) ∈ K := by
      have := K.mul_mem_left (op (M 1 0 0)) hw
      rw [opmul, eq_M w.unop, M_mul_M] at this
      simpa using this
    have := K.mul_mem_left (op (M (entA x.unop) 0 0)) hw'
    rw [opmul, unop_op, M_mul_M] at this
    rw [opmul, eq_M x.unop, M_mul_M]
    simpa [mul_comm] using this
  · obtain ⟨k, hk⟩ := Zpinf.exists_two_pow_smul_eq_zero (entN x.unop)
    obtain ⟨v, hv⟩ := bound_cancel_r69 ha
    refine Or.inr ⟨J + k + v, fun r hr => hv _ _ ?_⟩
    have h1 := hJ _ (mem_lcolon.mp hr)
    rw [unop_mul, entN_mul97] at h1
    have h2 : ((2 : ℤ_[2]) ^ (J + k)) • (entA x.unop • entN r.unop + entB r.unop • entN x.unop)
        = 0 := by
      rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
    have h3 : ((2 : ℤ_[2]) ^ (J + k)) • entB r.unop • entN x.unop = 0 := by
      rw [smul_comm, Zpinf.two_pow_smul_eq_zero_of_le hk (by omega), smul_zero]
    rwa [smul_add, h3, add_zero] at h2

end R_97

open R_97 in
/-- **`R_97` is left coherent** (`PROP_000087`, left): finitely generated left ideals are the
*good* ones, and goodness passes to colon ideals (`R_97`). -/
@[dart_ring_property]
theorem P_87_left_R_97 : P_87.left R_97 :=
  coherent_of_fg_lcolon fun _ hI a => fg_of_good (good_lcolon (good_of_fg hI) a)

open R_97 in
/-- **`R_97` is right coherent** (`PROP_000087`, right): the mirror argument, with the roles of
the diagonal entries `ℤ_(2)` and `ℤ₂` exchanged (`R_97`). -/
@[dart_ring_property]
theorem P_87_right_R_97 : P_87.right R_97 :=
  coherent_of_fg_lcolon fun _ hI a => fg_of_goodR (goodR_lcolon (goodR_of_fg hI) a)

end DartLean
