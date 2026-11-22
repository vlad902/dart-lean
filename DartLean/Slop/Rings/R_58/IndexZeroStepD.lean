module

public import DartLean.Slop.Rings.R_58.IndexZeroTorsion

@[expose] public section

namespace DartLean

/-! # Every vector is torsion

Let `D` satisfy `R_58.Hyp D`.  Then every `v ∈ V` is killed by some `p(D)`, `p ≠ 0`
(`R_58.mem_torsion`).

*Proof.* Otherwise `N = V / T` (`T` = torsion) is a nonzero `k(t)`-vector space
(`exists_sub_mem_ker`), so it has a Prüfer quotient `N = Y' ⊕ span{eⱼ}`, `t eⱼ₊₁ = eⱼ`, `t e₀ ∈ Y'`
(`R_58`).  Lift the `eⱼ` to `zⱼ ∈ V`; the defects `D zⱼ₊₁ − zⱼ` lie in `T`.  Split `V = K ⊕ R` with
`K = ker D^M` finite-dimensional and `D` bijective on `R` (Fitting); correcting the `zⱼ` by elements
of `R ∩ T` pushes every defect into `K`.  With `Y = q⁻¹ Y'` (exactly `D`-invariant) and `Z = span
{zⱼ}`, the projection onto `Z` commutes with `D` up to the finite rank `K + k·D z₀`, and the
compression of `D` to `Z` is the backward shift: surjective with one-dimensional kernel, so index `1
≠ 0`. -/

namespace R_58

open LinearMap Submodule Polynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {D : Module.End k V}

variable (D) in
/-- The torsion subspace of `(V, D)`. -/
def torsion : Submodule k V where
  carrier := {v | ∃ p : k[X], p ≠ 0 ∧ aeval D p v = 0}
  add_mem' := fun {a b} ⟨p, hp, ha⟩ ⟨q, hq, hb⟩ => ⟨p * q, mul_ne_zero hp hq, by
    have e1 : aeval D (p * q) a = 0 := by rw [mul_comm, DartLean.R_58.aeval_mul_apply, ha, map_zero]
    have e2 : aeval D (p * q) b = 0 := by rw [DartLean.R_58.aeval_mul_apply, hb, map_zero]
    rw [map_add, e1, e2, add_zero]⟩
  zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
  smul_mem' := fun c v ⟨p, hp, hv⟩ => ⟨p, hp, by rw [map_smul, hv, smul_zero]⟩

theorem mem_torsion_iff {v : V} : v ∈ torsion D ↔ ∃ p : k[X], p ≠ 0 ∧ aeval D p v = 0 :=
  Iff.rfl

theorem aeval_mem_torsion {p : k[X]} (hp : p ≠ 0) {v : V} (h : aeval D p v ∈ torsion D) :
    v ∈ torsion D := by
  obtain ⟨q, hq, hv⟩ := h
  exact ⟨q * p, mul_ne_zero hq hp, by rw [DartLean.R_58.aeval_mul_apply, hv]⟩

theorem torsion_le_comap : torsion D ≤ (torsion D).comap D := fun v ⟨p, hp, hv⟩ =>
  ⟨p, hp, by
    have := DartLean.R_58.aeval_comm D p X v
    rw [aeval_X] at this
    rw [this, hv, map_zero]⟩

theorem aeval_mapQ (p : k[X]) (v : V) :
    aeval ((torsion D).mapQ (torsion D) D torsion_le_comap) p ((torsion D).mkQ v) =
      (torsion D).mkQ (aeval D p v) := by
  set t := (torsion D).mapQ (torsion D) D torsion_le_comap
  have hpow : ∀ n : ℕ, (t ^ n) ((torsion D).mkQ v) = (torsion D).mkQ ((D ^ n) v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq,
      map_add]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, hpow, map_smul]

/-- Every vector is torsion. -/
theorem mem_torsion (hD : Hyp D) (v₀ : V) : v₀ ∈ torsion D := by
  classical
  by_contra hv₀
  set T := torsion D with hTdef
  set t := T.mapQ T D torsion_le_comap with htdef
  set q := T.mkQ with hqdef
  have hqD : ∀ x : V, q (D x) = t (q x) := fun x => rfl
  -- `N = V / T` is a `k(t)`-vector space
  have htf : ∀ p : k[X], p ≠ 0 → Function.Injective (aeval t p) := by
    intro p hp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective T x
    rw [aeval_mapQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact aeval_mem_torsion hp hx
  have hdiv : ∀ p : k[X], p ≠ 0 → Function.Surjective (aeval t p) := by
    intro p hp x
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective T x
    obtain ⟨w, m, hw⟩ := exists_sub_mem_ker hD hp a
    refine ⟨q w, ?_⟩
    rw [aeval_mapQ, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨p ^ m, pow_ne_zero _ hp, hw⟩
  have hn : q v₀ ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hv₀
  obtain ⟨Y', e, hY't, hYe, hli, he0, hsh⟩ := R_58.exists_prufer t htf hdiv hn
  set Y := Y'.comap q with hYdef
  have hTY : T ≤ Y := fun x hx => by
    change q x ∈ Y'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Y'.zero_mem
  have hYD : ∀ y ∈ Y, D y ∈ Y := fun y hy => by
    change q (D y) ∈ Y'
    rw [hqD]
    exact hY't _ hy
  -- lifts of the `eⱼ`
  choose z hz using fun j => Submodule.mkQ_surjective T (e j)
  -- the Fitting splitting for `X`
  obtain ⟨M, hM, hKR⟩ := exists_isCompl_ker_range hD (X_ne_zero (R := k))
  set f := aeval D ((X : k[X]) ^ M) with hfdef
  set K := ker f with hKdef
  set R := range f with hRdef
  have hKfin : FiniteDimensional k K := hD.fin _ (pow_ne_zero _ X_ne_zero)
  have hKT : K ≤ T := fun x hx => ⟨_, pow_ne_zero M X_ne_zero, hx⟩
  have hDX : ∀ x : V, D x = aeval D (X : k[X]) x := fun x => by rw [aeval_X]
  have hpre : ∀ r : V, ∃ r' : V, r ∈ R ⊓ T → r' ∈ R ⊓ T ∧ D r' = r := by
    intro r
    by_cases hr : r ∈ R ⊓ T
    · obtain ⟨⟨u, rfl⟩, hrT⟩ := hr
      have hu : u ∈ K ⊔ R := hKR.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨κ, hκ, _, ⟨u', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
      refine ⟨f (aeval D ((X : k[X]) ^ (M - 1)) u'), fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨p, hp, hpr⟩ := hrT
        refine ⟨p * X, mul_ne_zero hp X_ne_zero, ?_⟩
        rw [DartLean.R_58.aeval_mul_apply, ← hDX]
        have : D (f (aeval D ((X : k[X]) ^ (M - 1)) u')) = f (κ + f u') := by
          rw [map_add, mem_ker.mp hκ, zero_add, hDX, hfdef, ← DartLean.R_58.aeval_mul_apply,
            ← DartLean.R_58.aeval_mul_apply, ← DartLean.R_58.aeval_mul_apply]
          rw [← pow_succ', ← pow_add, ← pow_add, show M + 1 + (M - 1) = M + M by omega]
        rw [this]
        exact hpr
      · rw [map_add, mem_ker.mp hκ, zero_add, hDX, hfdef, ← DartLean.R_58.aeval_mul_apply,
          ← DartLean.R_58.aeval_mul_apply, ← DartLean.R_58.aeval_mul_apply]
        rw [← pow_succ', ← pow_add, ← pow_add, show M + 1 + (M - 1) = M + M by omega]
    · exact ⟨0, fun h => absurd h hr⟩
  choose pre hpre using hpre
  -- defects and their `K`/`R` parts
  set δ : ℕ → V := fun j => D (z (j + 1)) - z j with hδ
  have hδT : ∀ j, δ j ∈ T := fun j => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change q (D (z (j + 1)) - z j) = 0
    rw [map_sub, hqD, hz, hz, hsh, sub_self]
  set κ : ℕ → V := fun j => K.projection R hKR (δ j) with hκdef
  set ρ : ℕ → V := fun j => δ j - κ j with hρdef
  have hκK : ∀ j, κ j ∈ K := fun j => projection_apply_mem _ _
  have hρR : ∀ j, ρ j ∈ R := fun j => by
    have h2 : ρ j = R.projection K hKR.symm (δ j) :=
      (projection_eq_self_sub_projection hKR (δ j)).symm
    rw [h2]
    exact projection_apply_mem _ _
  have hρT : ∀ j, ρ j ∈ T := fun j => T.sub_mem (hδT j) (hKT (hκK j))
  -- the corrections
  let h : ℕ → V := fun j => Nat.rec 0 (fun j hj => pre (hj - ρ j)) j
  have hh0 : h 0 = 0 := rfl
  have hhs : ∀ j, h (j + 1) = pre (h j - ρ j) := fun j => rfl
  have hhRT : ∀ j, h j ∈ R ⊓ T := by
    intro j
    induction j with
    | zero => exact ⟨R.zero_mem, T.zero_mem⟩
    | succ j ih =>
      rw [hhs]
      exact (hpre _ ⟨R.sub_mem ih.1 (hρR j), T.sub_mem ih.2 (hρT j)⟩).1
  have hDh : ∀ j, D (h (j + 1)) = h j - ρ j := fun j => by
    rw [hhs]
    exact (hpre _ ⟨R.sub_mem (hhRT j).1 (hρR j), T.sub_mem (hhRT j).2 (hρT j)⟩).2
  set z' : ℕ → V := fun j => z j + h j with hz'def
  have hz'q : ∀ j, q (z' j) = e j := fun j => by
    rw [hz'def, map_add, hz, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (hhRT j).2, add_zero]
  have hz'step : ∀ j, D (z' (j + 1)) = z' j + κ j := fun j => by
    simp only [hz'def, map_add, hDh]
    have : δ j = D (z (j + 1)) - z j := rfl
    have h2 : ρ j = δ j - κ j := rfl
    rw [h2, this]
    abel
  have hz'0 : D (z' 0) ∈ Y := by
    change q (D (z' 0)) ∈ Y'
    rw [hqD, hz'q]
    exact he0
  -- the complement `Z`
  have hqz' : (q : V →ₗ[k] V ⧸ T) ∘ z' = e := funext hz'q
  have hli' : LinearIndependent k z' := LinearIndependent.of_comp (q : V →ₗ[k] V ⧸ T)
    (hqz' ▸ hli)
  set Z := span k (Set.range z') with hZdef
  have hqlc : ∀ l : ℕ →₀ k, q (Finsupp.linearCombination k z' l) =
      Finsupp.linearCombination k e l := fun l => by
    rw [Finsupp.apply_linearCombination, hqz']
  have hlcZ : ∀ l, Finsupp.linearCombination k z' l ∈ Z := fun l => by
    rw [hZdef, ← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ l
  have hlce : ∀ l, Finsupp.linearCombination k e l ∈ span k (Set.range e) := fun l => by
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ l
  have hZY : IsCompl Z Y := by
    refine IsCompl.of_eq ((Submodule.eq_bot_iff _).mpr fun x ⟨hxZ, hxY⟩ => ?_) ?_
    · obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxZ
      rw [← Finsupp.linearCombination_apply] at hxY ⊢
      have h1 : q (Finsupp.linearCombination k z' l) ∈ Y' ⊓ span k (Set.range e) :=
        ⟨hxY, by rw [hqlc]; exact hlce l⟩
      rw [hYe.inf_eq_bot, Submodule.mem_bot, hqlc] at h1
      rw [(linearIndependent_iff.mp hli) l h1, map_zero]
    · refine eq_top_iff.mpr fun v _ => ?_
      have hv : q v ∈ Y' ⊔ span k (Set.range e) := hYe.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨y', hy', s, hs, hsum⟩ := Submodule.mem_sup.mp hv
      obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
      rw [← Finsupp.linearCombination_apply] at hsum
      set w := Finsupp.linearCombination k z' l
      have hwZ : w ∈ Z := hlcZ l
      have hvw : v - w ∈ Y := by
        change q (v - w) ∈ Y'
        rw [map_sub, ← hsum, hqlc, add_sub_cancel_right]
        exact hy'
      rw [show v = w + (v - w) by abel]
      exact Submodule.add_mem_sup hwZ hvw
  set B := Z.projection Y hZY with hBdef
  have hBY : ∀ y ∈ Y, B y = 0 := fun y hy => projection_apply_of_mem_right hZY hy
  have hBZ : ∀ x ∈ Z, B x = x := fun x hx => projection_apply_of_mem_left hZY hx
  -- the commutator has finite rank
  set W := K ⊔ span k {D (z' 0)} with hWdef
  have hWfin : FiniteDimensional k W := by
    rw [hWdef]
    infer_instance
  have hZW : ∀ x ∈ Z, D x - B (D x) ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      cases j with
      | zero =>
        rw [hBY _ hz'0, sub_zero]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      | succ j =>
        rw [hz'step, map_add, hBZ _ (subset_span ⟨j, rfl⟩), hBY _ (hTY (hKT (hκK j))),
          add_zero, add_sub_cancel_left]
        exact Submodule.mem_sup_left (hκK j)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact W.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, map_smul, ← smul_sub]
      exact W.smul_mem a hx
  have hcomm : (B * D - D * B).HasFiniteRange := by
    refine hasFiniteRange_iff_range.mpr (Submodule.FG.of_le (Module.Finite.iff_fg.mp hWfin) ?_)
    rintro _ ⟨v, rfl⟩
    have hvY : v - B v ∈ Y := by
      rw [hBdef, ← projection_eq_self_sub_projection]
      exact projection_apply_mem _ _
    have hBv : B v ∈ Z := projection_apply_mem _ _
    have : (B * D - D * B) v = -(D (B v) - B (D (B v))) := by
      have e1 : B (D v) = B (D (B v)) := by
        have hDv : D v = D (B v) + D (v - B v) := by rw [← map_add, add_sub_cancel]
        rw [hDv, map_add, hBY _ (hYD _ hvY), add_zero]
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, e1]
      abel
    rw [this]
    exact W.neg_mem (hZW _ hBv)
  have hidx := hD.corner Z Y hZY hYD hcomm X X_ne_zero
  rw [aeval_X] at hidx
  set c := R_58.corner hZY D with hcdef
  -- the compression is the backward shift
  set b := Module.Basis.span hli' with hbdef
  have hb : ∀ j, ((b j : Z) : V) = z' j := fun j => by rw [hbdef, Module.Basis.span_apply]
  have hcV : ∀ x : Z, ((c x : Z) : V) = B (D x) := fun x => rfl
  have hc0 : c (b 0) = 0 := Subtype.ext (by rw [hcV, hb, hBY _ hz'0]; rfl)
  have hcs : ∀ j, c (b (j + 1)) = b j := fun j => Subtype.ext (by
    rw [hcV, hb, hz'step, map_add, hBZ _ (subset_span ⟨j, rfl⟩), hBY _ (hTY (hKT (hκK j))),
      add_zero, hb])
  have hcsurj : Function.Surjective c := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨b (j + 1), hcs j⟩
  have hcoord : ∀ (j : ℕ) (x : Z), b.repr (c x) j = b.repr x (j + 1) := by
    intro j x
    have : (b.coord j).comp c = b.coord (j + 1) := by
      refine b.ext fun i => ?_
      cases i with
      | zero =>
        rw [LinearMap.comp_apply, hc0, map_zero, Module.Basis.coord_apply, b.repr_self,
          Finsupp.single_apply, ite_eq_right (by omega)]
      | succ i =>
        rw [LinearMap.comp_apply, hcs, Module.Basis.coord_apply, Module.Basis.coord_apply,
          b.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        simp
    exact LinearMap.congr_fun this x
  have hker : ker c ≤ span k {b 0} := by
    intro x hx
    rw [mem_ker] at hx
    rw [Submodule.mem_span_singleton]
    refine ⟨b.repr x 0, b.ext_elem fun i => ?_⟩
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    cases i with
    | zero => simp
    | succ i =>
      rw [ite_eq_right (by omega), smul_zero, ← hcoord, hx, map_zero, Finsupp.zero_apply]
  have hkerfin : FiniteDimensional k (ker c) := Submodule.finiteDimensional_of_le hker
  have hpos : 0 < Module.finrank k (ker c) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨b 0, mem_ker.mpr hc0⟩, fun h0 => b.ne_zero 0 (congrArg Subtype.val h0)⟩
  rw [index_of_surjective hcsurj] at hidx
  omega

end R_58

end DartLean
