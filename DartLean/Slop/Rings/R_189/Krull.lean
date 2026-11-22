module

public import DartLean.Slop.Rings.R_189.Retract
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `DIM_000001` (classical Krull dimension) for `RING_000189`: `∞`

`log` is injective on `Y = (0, ∞)` and maps `Y` onto `ℝ`, so it induces a graph map from the
subgraph `E_{F(Y)}` onto `E_{F(ℝ)}`.  Killing the vertices and edges that leave `Y`, this is an
algebra endomorphism `ρ` of `R_189` (`R_189.logHom`) which is **surjective** (`exp` gives
preimages of the generators) but **not injective** (it kills the vertex `{-1}`).  Since `R_189` is
prime (`P_9_R_189`), the kernels of `ρ, ρ², …` form a strictly increasing chain of primes
(`ringClassicalKrullDim_eq_top_of_surjective_endo`).

In graph terms these are the graded primes `I(H_n)` with `H_n` the finite sets leaving
`exp^{∘n}`-images of `ℝ`: Abrams–Bell–Rangaswamy's primes of `L(E)` for the downward directed
complements `F(Yₙ)`. -/

namespace R_189

open CohnPath

/-! ### Algebra maps out of `R_189` from Cuntz–Krieger systems -/

/-- The generator assignment of a Cuntz–Krieger system. -/
noncomputable def liftGen {A : Type*} [Ring A] (S : CKSys A src189 rng189) : Gen189 → A
  | .vert v => S.pv v
  | .edge e => S.pe e
  | .star e => S.ps e

/-- **Universal property**: a Cuntz–Krieger system in a `ℚ`-algebra `A` induces `R_189 →ₐ[ℚ] A`. -/
noncomputable def liftCK {A : Type*} [Ring A] [Algebra ℚ A] (S : CKSys A src189 rng189) :
    R_189 →ₐ[ℚ] A :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (liftGen S), by
    intro a b h
    induction h with
    | V_same v => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.v_same v
    | V_diff v w hvw =>
        simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, liftGen]; exact S.v_diff v w hvw
    | E1_src e => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.e1_src e
    | E1_rng e => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.e1_rng e
    | E2_rng e => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.e2_rng e
    | E2_src e => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.e2_src e
    | CK1_same e => simp only [map_mul, FreeAlgebra.lift_ι_apply, liftGen]; exact S.ck1_same e
    | CK1_diff e f hef =>
        simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, liftGen]; exact S.ck1_diff e f hef⟩

theorem liftCK_pv {A : Type*} [Ring A] [Algebra ℚ A] (S : CKSys A src189 rng189) (v : Vert189) :
    liftCK S (S189.pv v) = S.pv v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem liftCK_pe {A : Type*} [Ring A] [Algebra ℚ A] (S : CKSys A src189 rng189) (e : Edge189) :
    liftCK S (S189.pe e) = S.pe e :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem liftCK_ps {A : Type*} [Ring A] [Algebra ℚ A] (S : CKSys A src189 rng189) (e : Edge189) :
    liftCK S (S189.ps e) = S.ps e :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-! ### The `log` map on `F((0, ∞))` -/

/-- The image of a vertex under `log`. -/
noncomputable def logV (v : Vert189) : Vert189 := ⟨v.val.image Real.log, v.property.image _⟩

/-- The image of a vertex under `exp`. -/
noncomputable def expV (v : Vert189) : Vert189 := ⟨v.val.image Real.exp, v.property.image _⟩

/-- The positive half-line. -/
def Ypos : Set ℝ := Set.Ioi 0

theorem logV_ssubset {s t : Vert189} (ht : VIn Ypos t) (hst : (s.val : Finset ℝ) ⊂ t.val) :
    (logV s).val ⊂ (logV t).val := by
  classical
  have hinj : Set.InjOn Real.log (t.val : Set ℝ) :=
    Real.log_injOn_pos.mono fun x hx => ht x hx
  refine (Finset.ssubset_iff_of_subset (Finset.image_subset_image hst.subset)).2 ?_
  obtain ⟨x, hxt, hxs⟩ := (Finset.ssubset_iff_of_subset hst.subset).1 hst
  refine ⟨Real.log x, Finset.mem_image_of_mem _ hxt, fun hmem => hxs ?_⟩
  obtain ⟨y, hys, hyx⟩ := Finset.mem_image.1 hmem
  rwa [← hinj (hst.subset hys) hxt hyx]

theorem logV_inj {v w : Vert189} (hv : VIn Ypos v) (hw : VIn Ypos w) (h : logV v = logV w) :
    v = w := by
  classical
  have hinj : Set.InjOn Real.log ((v.val : Set ℝ) ∪ w.val) :=
    Real.log_injOn_pos.mono fun x hx => hx.elim (hv x) (hw x)
  have h' : Real.log '' (v.val : Set ℝ) = Real.log '' (w.val : Set ℝ) := by
    have := congrArg (fun u : Vert189 => ((u.val : Finset ℝ) : Set ℝ)) h
    simpa [logV, Finset.coe_image] using this
  refine Subtype.ext (Finset.coe_injective ?_)
  exact (hinj.image_eq_image_iff Set.subset_union_left Set.subset_union_right).1 h'

open scoped Classical in
/-- The image of an edge under `log` (the edge itself when `log` does not give an edge). -/
noncomputable def logE (e : Edge189) : Edge189 :=
  if h : (logV (src189 e)).val ⊂ (logV (rng189 e)).val then ⟨(logV (src189 e), logV (rng189 e)), h⟩
  else e

theorem logE_of {e : Edge189} (he : VIn Ypos (rng189 e)) :
    logE e = ⟨(logV (src189 e), logV (rng189 e)), logV_ssubset he e.property⟩ := by
  exact dite_eq_left (logV_ssubset he e.property)

theorem src_logE {e : Edge189} (he : VIn Ypos (rng189 e)) : src189 (logE e) = logV (src189 e) := by
  rw [logE_of he]; rfl

theorem rng_logE {e : Edge189} (he : VIn Ypos (rng189 e)) : rng189 (logE e) = logV (rng189 e) := by
  rw [logE_of he]; rfl

theorem logE_inj {e f : Edge189} (he : VIn Ypos (rng189 e)) (hf : VIn Ypos (rng189 f))
    (h : logE e = logE f) : e = f := by
  have h1 : src189 (logE e) = src189 (logE f) := by rw [h]
  have h2 : rng189 (logE e) = rng189 (logE f) := by rw [h]
  rw [src_logE he, src_logE hf] at h1
  rw [rng_logE he, rng_logE hf] at h2
  have hs := logV_inj (VIn_src he) (VIn_src hf) h1
  have hr := logV_inj he hf h2
  exact Subtype.ext (Prod.ext hs hr)

open scoped Classical in
/-- The Cuntz–Krieger system of `log`: keep what lies over `(0, ∞)` and take its `log`-image. -/
noncomputable def logCK : CKSys R_189 src189 rng189 where
  pv v := if VIn Ypos v then S189.pv (logV v) else 0
  pe e := if VIn Ypos (rng189 e) then S189.pe (logE e) else 0
  ps e := if VIn Ypos (rng189 e) then S189.ps (logE e) else 0
  v_same v := by
    split_ifs
    · exact S189.v_same _
    · exact mul_zero 0
  v_diff v w hvw := by
    split_ifs with hv hw
    · exact S189.v_diff _ _ fun h => hvw (logV_inj hv hw h)
    all_goals simp
  e1_src e := by
    by_cases he : VIn Ypos (rng189 e)
    · rw [ite_eq_left (VIn_src he), ite_eq_left he, ← src_logE he]; exact S189.e1_src _
    · simp [he]
  e1_rng e := by
    by_cases he : VIn Ypos (rng189 e)
    · rw [ite_eq_left he, ite_eq_left he, ← rng_logE he]; exact S189.e1_rng _
    · simp [he]
  e2_rng e := by
    by_cases he : VIn Ypos (rng189 e)
    · rw [ite_eq_left he, ite_eq_left he, ← rng_logE he]; exact S189.e2_rng _
    · simp [he]
  e2_src e := by
    by_cases he : VIn Ypos (rng189 e)
    · rw [ite_eq_left (VIn_src he), ite_eq_left he, ← src_logE he]; exact S189.e2_src _
    · simp [he]
  ck1_same e := by
    by_cases he : VIn Ypos (rng189 e)
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he, ← rng_logE he]; exact S189.ck1_same _
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, mul_zero]
  ck1_diff e f hef := by
    by_cases he : VIn Ypos (rng189 e)
    · by_cases hf : VIn Ypos (rng189 f)
      · rw [ite_eq_left he, ite_eq_left hf]
        exact S189.ck1_diff _ _ fun h => hef (logE_inj he hf h)
      · rw [ite_eq_right hf, mul_zero]
    · simp [he]

/-- The endomorphism `ρ` of `R_189` induced by `log` on `F((0, ∞))`. -/
noncomputable def logHom : R_189 →ₐ[ℚ] R_189 := liftCK logCK

theorem VIn_expV (v : Vert189) : VIn Ypos (expV v) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
  exact Real.exp_pos y

theorem logV_expV (v : Vert189) : logV (expV v) = v := by
  refine Subtype.ext ?_
  change (v.val.image Real.exp).image Real.log = v.val
  rw [Finset.image_image]
  have : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [this, Finset.image_id]

/-- The `exp`-lift of an edge. -/
noncomputable def expE (e : Edge189) : Edge189 :=
  ⟨(expV (src189 e), expV (rng189 e)), by
    change (src189 e).val.image Real.exp ⊂ (rng189 e).val.image Real.exp
    exact Finset.image_ssubset_image Real.exp_injective |>.2 e.property⟩

theorem logE_expE (e : Edge189) : logE (expE e) = e := by
  rw [logE_of (e := expE e) (VIn_expV _)]
  exact Subtype.ext (Prod.ext (logV_expV _) (logV_expV _))

theorem logHom_surjective : Function.Surjective logHom := by
  classical
  have hle : Algebra.adjoin ℚ (Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps) ≤
      logHom.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨v, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩)
    · refine ⟨S189.pv (expV v), ?_⟩
      change liftCK logCK _ = _
      rw [liftCK_pv]
      change (if VIn Ypos (expV v) then S189.pv (logV (expV v)) else 0) = _
      rw [ite_eq_left (VIn_expV v), logV_expV]
    · refine ⟨S189.pe (expE e), ?_⟩
      change liftCK logCK _ = _
      rw [liftCK_pe]
      have hv : VIn Ypos (rng189 (expE e)) := VIn_expV (rng189 e)
      change (if VIn Ypos (rng189 (expE e)) then S189.pe (logE (expE e)) else 0) = _
      rw [ite_eq_left hv, logE_expE]
    · refine ⟨S189.ps (expE e), ?_⟩
      change liftCK logCK _ = _
      rw [liftCK_ps]
      have hv : VIn Ypos (rng189 (expE e)) := VIn_expV (rng189 e)
      change (if VIn Ypos (rng189 (expE e)) then S189.ps (logE (expE e)) else 0) = _
      rw [ite_eq_left hv, logE_expE]
  rw [adjoin_gens_eq_top, top_le_iff] at hle
  intro y
  have : y ∈ logHom.range := hle ▸ Algebra.mem_top
  exact this

/-- The vertex `{-1}`, which `log` does not see. -/
noncomputable def vNeg : Vert189 := ⟨{-1}, Finset.singleton_nonempty _⟩

theorem logHom_vNeg : logHom (S189.pv vNeg) = 0 := by
  classical
  change liftCK logCK _ = _
  rw [liftCK_pv]
  change (if VIn Ypos vNeg then S189.pv (logV vNeg) else 0) = 0
  rw [ite_eq_right]
  intro h
  have := h (-1) (Finset.mem_singleton_self _)
  simp [Ypos] at this
  linarith

end R_189

end DartLean
