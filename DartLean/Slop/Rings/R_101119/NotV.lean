module

public import DartLean.Slop.Rings.R_101119.Dictionary
public import DartLean.Slop.RingProperties.P_75.Def
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-! # Ultrapowers of `RING_000108` are not left V-rings

Let `T = R_108 prm = k[y; D]`, `𝒰` a non-principal ultrafilter on `ℕ` and `A = T^ℕ/𝒰`
(`Filter.Germ`). We build a left ideal `I` of `A` and
`b = [yⁿ]` with `0 ≠ b + I ∈ Rad(A/I)`, so `A` is not a left V-ring (`P_75`).

Everything is done on representative sequences. `C` is the field of constants of `k`, `τ′ = 1`,
`ε : C[X] → k` is `P ↦ P(τ)` (injective), and `J = C^ℕ/𝒰`.

* **Bad values.** `C[X]` injects into `C` (`C` is infinite), so the germs of `C[X]`-sequences
  inject into `J` (`ι`). Put `c(ι q) = q(t) + 1` coordinatewise (`crep`): no germ of polynomials
  `q` satisfies `q(t) = c(t)` for every `t ∈ J` (the diagonal argument replacing the counting
  step).
* **The internal cosets.** For a finite `E ⊆ J`, `S_{E,n} = {P : deg P < n, P(tₙ) = c(t)ₙ, t ∈ E}`
  (`Sset`), with direction `W_{E,n}` (`Wsub`) and a chosen point `a_{E,n}` (`aE`). For `𝒰`-almost
  all `n` these are nonempty (Lagrange interpolation, `fip`), but no germ lies in all of them.
* **The ideal.** `F_{E,n} = C·(τⁿ + ε a_{E,n}) + ε W_{E,n}` is finitely generated, hence
  `F_{E,n} = V(x_{E,n})` (`DiffPoly.exists_ev_eq_iff`); `f_E = [x_{E,n}]` and
  `I = Σ_E A f_E`, `b = [yⁿ]`.
* `bA_notMem`: `b ∉ I`, since any finitely many `f_E` have a common zero `τⁿ + ε P` with
  `yⁿ(τⁿ + ε P) = n! ≠ 0`.
* `core`: if `1 = m + r b` and `A m + A f_E ≠ A` for every `E`, then (by the hard half of (D3) in
  each coordinate) `m` has a common nonzero zero with each `f_E`; normalising, `m` kills
  `τⁿ + ε q_E` with `q_E ∈ S_E`, and `V(m) ∩ V(b) = 0` makes `q_E` independent of `E`, a germ
  lying in every `S_E`. Contradiction.
-/

namespace DartLean

namespace R_101119

universe u

open Polynomial DiffPoly Filter R_108

variable (prm : R_108.Param.{u}) (𝒰 : Ultrafilter ℕ)

/-- The constants of `k`. -/
abbrev Cn : Type u := ↥(DiffPoly.consts prm.D)

/-- An antiderivative of `1`. -/
noncomputable def tau : prm.k := Classical.choose (exists_d_eq_one prm)

theorem d_tau : prm.D (tau prm) = 1 := Classical.choose_spec (exists_d_eq_one prm)

/-- `ε P = P(τ)`. -/
noncomputable abbrev ε : (Cn prm)[X] →ₐ[Cn prm] prm.k := aeval (tau prm)

theorem ε_X_pow (n : ℕ) : ε prm (Polynomial.X ^ n : (Cn prm)[X]) = tau prm ^ n := by simp

theorem act_X_pow_ε_eq_zero {n : ℕ} {P : (Cn prm)[X]} (hP : P ∈ degreeLT (Cn prm) n) :
    act prm (R_108.X prm ^ n) (ε prm P) = 0 :=
  ev_X_pow_aevalTau_eq_zero (d_tau prm) hP

theorem act_X_pow_tau_pow (n : ℕ) : act prm (R_108.X prm ^ n) (tau prm ^ n) = n.factorial := by
  rw [← ε_X_pow]; exact ev_X_pow_aevalTau_X_pow (d_tau prm) n

/-! ### Representatives of germs -/

section Germs

variable {β : Type*}

/-- A representative sequence of a germ. -/
noncomputable def gout (g : (𝒰 : Filter ℕ).Germ β) : ℕ → β := Quotient.out g

theorem coe_gout (g : (𝒰 : Filter ℕ).Germ β) : ((gout 𝒰 g : ℕ → β) : (𝒰 : Filter ℕ).Germ β) = g :=
  Quotient.out_eq g

theorem gout_coe (f : ℕ → β) : gout 𝒰 (f : (𝒰 : Filter ℕ).Germ β) =ᶠ[𝒰] f :=
  Germ.coe_eq.mp (coe_gout 𝒰 _)

end Germs

/-! ### The bad value function -/

theorem exists_emb : Nonempty ((Cn prm)[X] ↪ Cn prm) := by
  have : Infinite (Cn prm) := Infinite.of_injective (Nat.cast : ℕ → Cn prm) Nat.cast_injective
  rw [← Cardinal.le_def]
  exact cardinalMk_le_max.trans (max_eq_left (Cardinal.aleph0_le_mk _)).le

/-- An injection `C[X] ↪ C`. -/
noncomputable def emb : (Cn prm)[X] ↪ Cn prm := Classical.choice (exists_emb prm)

/-- The induced injection of germs. -/
noncomputable def ι (q : (𝒰 : Filter ℕ).Germ (Cn prm)[X]) : (𝒰 : Filter ℕ).Germ (Cn prm) :=
  q.map (emb prm)

theorem ι_injective : Function.Injective (ι prm 𝒰) := by
  intro a b h
  induction a using Germ.inductionOn with | _ f => ?_
  induction b using Germ.inductionOn with | _ g => ?_
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono fun n hn => (emb prm).injective hn)

open Classical in
/-- The bad values `c(t)`, coordinatewise: `c(ι q) = q(t) + 1`. -/
noncomputable def crep (t : (𝒰 : Filter ℕ).Germ (Cn prm)) (n : ℕ) : Cn prm :=
  if h : ∃ q, ι prm 𝒰 q = t then (gout 𝒰 (Classical.choose h) n).eval (gout 𝒰 t n) + 1 else 0

/-! ### The internal cosets -/

/-- `S_{E,n}`. -/
def Sset (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) : Set (Cn prm)[X] :=
  {P | P ∈ degreeLT (Cn prm) n ∧ ∀ t ∈ E, P.eval (gout 𝒰 t n) = crep prm 𝒰 t n}

/-- `W_{E,n}`, the direction of `S_{E,n}`. -/
noncomputable def Wsub (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) :
    Submodule (Cn prm) (Cn prm)[X] :=
  degreeLT (Cn prm) n ⊓ ⨅ t ∈ E, LinearMap.ker (leval (gout 𝒰 t n))

variable {prm 𝒰}

theorem mem_Wsub {E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} {n : ℕ} {P : (Cn prm)[X]} :
    P ∈ Wsub prm 𝒰 E n ↔ P ∈ degreeLT (Cn prm) n ∧ ∀ t ∈ E, P.eval (gout 𝒰 t n) = 0 := by
  simp [Wsub, Submodule.mem_iInf]

theorem sub_mem_Wsub {E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} {n : ℕ} {P Q : (Cn prm)[X]}
    (hP : P ∈ Sset prm 𝒰 E n) (hQ : Q ∈ Sset prm 𝒰 E n) : P - Q ∈ Wsub prm 𝒰 E n :=
  mem_Wsub.mpr ⟨Submodule.sub_mem _ hP.1 hQ.1, fun t ht => by
    rw [eval_sub, hP.2 t ht, hQ.2 t ht, sub_self]⟩

theorem add_mem_Sset {E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} {n : ℕ} {P w : (Cn prm)[X]}
    (hP : P ∈ Sset prm 𝒰 E n) (hw : w ∈ Wsub prm 𝒰 E n) : P + w ∈ Sset prm 𝒰 E n := by
  rw [mem_Wsub] at hw
  exact ⟨Submodule.add_mem _ hP.1 hw.1, fun t ht => by
    rw [eval_add, hP.2 t ht, hw.2 t ht, add_zero]⟩

theorem Sset_mono {E E' : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} (h : E ⊆ E') (n : ℕ) :
    Sset prm 𝒰 E' n ⊆ Sset prm 𝒰 E n :=
  fun _ hP => ⟨hP.1, fun t ht => hP.2 t (h ht)⟩

variable (prm 𝒰)

open Classical in
/-- A chosen point `a_{E,n}` of `S_{E,n}`. -/
noncomputable def aE (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) : (Cn prm)[X] :=
  if h : (Sset prm 𝒰 E n).Nonempty then h.some else 0

theorem aE_mem {E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} {n : ℕ}
    (h : (Sset prm 𝒰 E n).Nonempty) : aE prm 𝒰 E n ∈ Sset prm 𝒰 E n := by
  rw [aE, dite_eq_left h]; exact h.some_mem

/-- **Finite intersection property**: each `S_E` is nonempty for `𝒰`-almost all `n`. -/
theorem fip (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) :
    ∀ᶠ n in (𝒰 : Filter ℕ), (Sset prm 𝒰 E n).Nonempty := by
  classical
  have hcard : ∀ᶠ n in (𝒰 : Filter ℕ), E.card ≤ n :=
    h𝒰 (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
  have hinj : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ t ∈ E, ∀ t' ∈ E, t ≠ t' → gout 𝒰 t n ≠ gout 𝒰 t' n := by
    rw [eventually_all_finset]; intro t _
    rw [eventually_all_finset]; intro t' _
    by_cases htt : t = t'
    · exact Eventually.of_forall fun n h => absurd htt h
    · have : ¬ (gout 𝒰 t =ᶠ[(𝒰 : Filter ℕ)] gout 𝒰 t') := fun he =>
        htt (by rw [← coe_gout 𝒰 t, ← coe_gout 𝒰 t']; exact Germ.coe_eq.mpr he)
      exact (Ultrafilter.eventually_not.mpr this).mono fun n hn _ => hn
  filter_upwards [hcard, hinj] with n hn hi
  have hI : Set.InjOn (fun t => gout 𝒰 t n) E := fun t ht t' ht' he =>
    by_contra fun hne => hi t ht t' ht' hne he
  refine ⟨Lagrange.interpolate E (fun t => gout 𝒰 t n) (fun t => crep prm 𝒰 t n), ?_,
    fun t ht => Lagrange.eval_interpolate_at_node _ hI ht⟩
  rw [mem_degreeLT]
  exact (Lagrange.degree_interpolate_lt _ hI).trans_le (by exact_mod_cast hn)

/-! ### The solution spaces `F_{E,n}` -/

/-- `F_{E,n} = C·(τⁿ + ε a_{E,n}) + ε W_{E,n}`. -/
noncomputable def Fsub (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) :
    Submodule (Cn prm) prm.k :=
  (Cn prm ∙ (tau prm ^ n + ε prm (aE prm 𝒰 E n))) ⊔ (Wsub prm 𝒰 E n).map (ε prm).toLinearMap

theorem Fsub_fg (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) : (Fsub prm 𝒰 E n).FG := by
  refine (Submodule.fg_span_singleton _).sup (Submodule.FG.map _ ?_)
  have : Module.Finite (Cn prm) (degreeLT (Cn prm) n) :=
    Module.Finite.equiv (degreeLTEquiv (Cn prm) n).symm
  exact (Module.Finite.iff_fg.mp this).of_le inf_le_left

theorem mem_Fsub_iff {E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))} {n : ℕ} {v : prm.k} :
    v ∈ Fsub prm 𝒰 E n ↔ ∃ κ : Cn prm, ∃ w ∈ Wsub prm 𝒰 E n,
      v = (κ : prm.k) * (tau prm ^ n + ε prm (aE prm 𝒰 E n)) + ε prm w := by
  rw [Fsub, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨κ, w, hw, by rw [Algebra.smul_def]; rfl⟩
  · rintro ⟨κ, w, hw, rfl⟩
    exact ⟨_, Submodule.smul_mem _ κ (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_map_of_mem hw, by rw [Algebra.smul_def]; rfl⟩

/-- `x_{E,n}` with `V(x_{E,n}) = F_{E,n}`. -/
noncomputable def xE (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) : R_108 prm :=
  Classical.choose (exists_ev_eq_iff prm.D (Fsub prm 𝒰 E n) (Fsub_fg prm 𝒰 E n))

theorem act_xE_eq_zero_iff (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) (n : ℕ) (v : prm.k) :
    act prm (xE prm 𝒰 E n) v = 0 ↔ v ∈ Fsub prm 𝒰 E n :=
  Classical.choose_spec (exists_ev_eq_iff prm.D (Fsub prm 𝒰 E n) (Fsub_fg prm 𝒰 E n)) v

/-! ### The left ideal -/

/-- The ultrapower `A = T^ℕ/𝒰`. -/
abbrev A : Type u := (𝒰 : Filter ℕ).Germ (R_108 prm)

/-- `f_E = [x_{E,n}]`. -/
noncomputable def fE (E : Finset ((𝒰 : Filter ℕ).Germ (Cn prm))) : A prm 𝒰 :=
  ((xE prm 𝒰 E : ℕ → R_108 prm) : A prm 𝒰)

/-- `b = [yⁿ]`. -/
noncomputable def bA : A prm 𝒰 := ((fun n : ℕ => R_108.X prm ^ n : ℕ → R_108 prm) : A prm 𝒰)

/-- `I = Σ_E A f_E`. -/
noncomputable def I : Submodule (A prm 𝒰) (A prm 𝒰) :=
  Submodule.span (A prm 𝒰) (Set.range (fE prm 𝒰))

/-- `z ∈ A` kills the sequence `v` for `𝒰`-almost all coordinates. -/
def Kills (z : A prm 𝒰) (v : ℕ → prm.k) : Prop :=
  ∀ z' : ℕ → R_108 prm, ((z' : A prm 𝒰) = z) → ∀ᶠ n in (𝒰 : Filter ℕ), act prm (z' n) (v n) = 0

variable {prm 𝒰}

theorem kills_coe (z' : ℕ → R_108 prm) (v : ℕ → prm.k) :
    Kills prm 𝒰 (z' : A prm 𝒰) v ↔ ∀ᶠ n in (𝒰 : Filter ℕ), act prm (z' n) (v n) = 0 :=
  ⟨fun h => h z' rfl, fun h z'' hz =>
    ((Germ.coe_eq.mp hz).and h).mono fun n ⟨h1, h2⟩ => by rw [h1]; exact h2⟩

theorem kills_zero (v : ℕ → prm.k) : Kills prm 𝒰 0 v := by
  rw [← Germ.coe_zero, kills_coe]
  exact Eventually.of_forall fun n => act_zero prm _

theorem kills_add {x y : A prm 𝒰} {v : ℕ → prm.k} (hx : Kills prm 𝒰 x v)
    (hy : Kills prm 𝒰 y v) : Kills prm 𝒰 (x + y) v := by
  induction x using Germ.inductionOn with | _ x' => ?_
  induction y using Germ.inductionOn with | _ y' => ?_
  rw [kills_coe] at hx hy
  rw [← Germ.coe_add, kills_coe]
  exact (hx.and hy).mono fun n ⟨h1, h2⟩ => by rw [Pi.add_apply, act_add, h1, h2, add_zero]

theorem kills_mul (r : A prm 𝒰) {z : A prm 𝒰} {v : ℕ → prm.k} (hz : Kills prm 𝒰 z v) :
    Kills prm 𝒰 (r * z) v := by
  induction r using Germ.inductionOn with | _ r' => ?_
  induction z using Germ.inductionOn with | _ z' => ?_
  rw [kills_coe] at hz
  rw [← Germ.coe_mul, kills_coe]
  exact hz.mono fun n hn => by rw [Pi.mul_apply, act_mul, hn, map_zero]

variable (prm 𝒰)

/-- **`b ∉ I`.** -/
theorem bA_notMem (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) : bA prm 𝒰 ∉ I prm 𝒰 := by
  classical
  intro hb
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset ((𝒰 : Filter ℕ).Germ (Cn prm))),
      ∀ v, (∀ E ∈ F, Kills prm 𝒰 (fE prm 𝒰 E) v) → Kills prm 𝒰 (bA prm 𝒰) v := by
    refine Submodule.span_induction (p := fun z _ => ∃ F : Finset (Finset _),
      ∀ v, (∀ E ∈ F, Kills prm 𝒰 (fE prm 𝒰 E) v) → Kills prm 𝒰 z v) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨E, rfl⟩
      exact ⟨{E}, fun v hv => hv E (Finset.mem_singleton_self E)⟩
    · exact ⟨∅, fun v _ => kills_zero v⟩
    · rintro x y _ _ ⟨F₁, h₁⟩ ⟨F₂, h₂⟩
      exact ⟨F₁ ∪ F₂, fun v hv => kills_add (h₁ v fun E hE => hv E (Finset.mem_union_left _ hE))
        (h₂ v fun E hE => hv E (Finset.mem_union_right _ hE))⟩
    · rintro r x _ ⟨F, h⟩
      exact ⟨F, fun v hv => kills_mul r (h v hv)⟩
  set Es := F.biUnion id
  let P : ℕ → (Cn prm)[X] := fun n => if h : (Sset prm 𝒰 Es n).Nonempty then h.some else 0
  let v : ℕ → prm.k := fun n => tau prm ^ n + ε prm (P n)
  have hP : ∀ᶠ n in (𝒰 : Filter ℕ), P n ∈ Sset prm 𝒰 Es n :=
    (fip prm 𝒰 h𝒰 Es).mono fun n hn => by simp only [P, dite_eq_left hn]; exact hn.some_mem
  have hv : ∀ E ∈ F, Kills prm 𝒰 (fE prm 𝒰 E) v := by
    intro E hE
    rw [fE, kills_coe]
    filter_upwards [hP] with n hn
    have hsub : Sset prm 𝒰 Es n ⊆ Sset prm 𝒰 E n :=
      Sset_mono (Finset.subset_biUnion_of_mem id hE) n
    have hne : (Sset prm 𝒰 E n).Nonempty := ⟨_, hsub hn⟩
    rw [act_xE_eq_zero_iff, mem_Fsub_iff]
    refine ⟨1, P n - aE prm 𝒰 E n, sub_mem_Wsub (hsub hn) (aE_mem prm 𝒰 hne), ?_⟩
    simp only [v, map_sub, OneMemClass.coe_one, one_mul]
    ring
  have hb' := (kills_coe _ _).mp (hF v hv)
  obtain ⟨n, hn, hPn⟩ := (hb'.and hP).exists
  change act prm (R_108.X prm ^ n) (tau prm ^ n + ε prm (P n)) = 0 at hn
  rw [map_add (act prm _), act_X_pow_tau_pow, act_X_pow_ε_eq_zero prm hPn.1, add_zero] at hn
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hn

/-- `V(1 − r yⁿ) ∩ V(yⁿ) = 0`, coordinatewise. -/
theorem eq_zero_of_act (r : R_108 prm) (n : ℕ) {w : prm.k}
    (h₁ : act prm (1 - r * R_108.X prm ^ n) w = 0) (h₂ : act prm (R_108.X prm ^ n) w = 0) :
    w = 0 := by
  rw [act_sub, act_one, act_mul, h₂, map_zero, sub_zero] at h₁
  exact h₁

/-- **The core of `not_P_75_left`**: no `m = 1 − r b` makes every `A m + A f_E` proper. -/
theorem core (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (r : A prm 𝒰)
    (hE : ∀ E, ¬ ∃ r₁ s₁ : A prm 𝒰, r₁ * (1 - r * bA prm 𝒰) + s₁ * fE prm 𝒰 E = 1) : False := by
  classical
  set r' := gout 𝒰 r
  let m' : ℕ → R_108 prm := fun n => 1 - r' n * R_108.X prm ^ n
  have hm : (1 - r * bA prm 𝒰 : A prm 𝒰) = ((m' : ℕ → R_108 prm) : A prm 𝒰) := by
    rw [← coe_gout 𝒰 r, bA, ← Germ.coe_mul, ← Germ.coe_one, ← Germ.coe_sub]; rfl
  -- (b) a common nonzero zero of `m` and `f_E`
  have hb : ∀ E, ∃ v : ℕ → prm.k, ¬ (∀ᶠ n in (𝒰 : Filter ℕ), v n = 0) ∧
      ∀ᶠ n in (𝒰 : Filter ℕ), act prm (m' n) (v n) = 0 ∧ v n ∈ Fsub prm 𝒰 E n := by
    intro E
    by_cases hG : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ g : prm.k,
        g ≠ 0 ∧ act prm (m' n) g = 0 ∧ act prm (xE prm 𝒰 E n) g = 0
    · let v : ℕ → prm.k := fun n => if h : ∃ g : prm.k,
          g ≠ 0 ∧ act prm (m' n) g = 0 ∧ act prm (xE prm 𝒰 E n) g = 0 then Classical.choose h
          else 0
      have hv : ∀ᶠ n in (𝒰 : Filter ℕ), v n ≠ 0 ∧ act prm (m' n) (v n) = 0 ∧
          act prm (xE prm 𝒰 E n) (v n) = 0 :=
        hG.mono fun n hn => by simp only [v, dite_eq_left hn]; exact Classical.choose_spec hn
      refine ⟨v, fun h0 => ?_, hv.mono fun n hn =>
        ⟨hn.2.1, (act_xE_eq_zero_iff prm 𝒰 E n _).mp hn.2.2⟩⟩
      obtain ⟨n, h1, h2⟩ := (h0.and hv).exists
      exact h2.1 h1
    · exfalso
      have hG' := Ultrafilter.eventually_not.mpr hG
      have hrs : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ r s : R_108 prm, r * m' n + s * xE prm 𝒰 E n = 1 :=
        hG'.mono fun n hn => exists_mul_add_mul_eq_one prm _ _ fun g h1 h2 => by
          by_contra hg; exact hn ⟨g, hg, h1, h2⟩
      let r₁ : ℕ → R_108 prm := fun n =>
        if h : ∃ r s : R_108 prm, r * m' n + s * xE prm 𝒰 E n = 1 then Classical.choose h else 0
      let s₁ : ℕ → R_108 prm := fun n =>
        if h : ∃ r s : R_108 prm, r * m' n + s * xE prm 𝒰 E n = 1 then
          Classical.choose (Classical.choose_spec h) else 0
      refine hE E ⟨(r₁ : A prm 𝒰), (s₁ : A prm 𝒰), ?_⟩
      rw [hm, fE, ← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_add, ← Germ.coe_one, Germ.coe_eq]
      exact hrs.mono fun n hn => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, r₁, s₁, dite_eq_left hn]
        exact Classical.choose_spec (Classical.choose_spec hn)
  -- (c) normalise: `m` kills `τⁿ + ε q_E` with `q_E ∈ S_E`
  have hc : ∀ E, ∃ q : ℕ → (Cn prm)[X], (∀ᶠ n in (𝒰 : Filter ℕ), q n ∈ Sset prm 𝒰 E n) ∧
      ∀ᶠ n in (𝒰 : Filter ℕ), act prm (m' n) (tau prm ^ n + ε prm (q n)) = 0 := by
    intro E
    obtain ⟨v, hv0, hv⟩ := hb E
    have hdec : ∀ n, v n ∈ Fsub prm 𝒰 E n → ∃ κ : Cn prm, ∃ w ∈ Wsub prm 𝒰 E n,
        v n = (κ : prm.k) * (tau prm ^ n + ε prm (aE prm 𝒰 E n)) + ε prm w :=
      fun n h => (mem_Fsub_iff prm 𝒰).mp h
    let κ : ℕ → Cn prm := fun n =>
      if h : v n ∈ Fsub prm 𝒰 E n then Classical.choose (hdec n h) else 0
    let w : ℕ → (Cn prm)[X] := fun n =>
      if h : v n ∈ Fsub prm 𝒰 E n then Classical.choose (Classical.choose_spec (hdec n h)) else 0
    have hκw : ∀ᶠ n in (𝒰 : Filter ℕ), w n ∈ Wsub prm 𝒰 E n ∧
        v n = (κ n : prm.k) * (tau prm ^ n + ε prm (aE prm 𝒰 E n)) + ε prm (w n) ∧
        act prm (m' n) (v n) = 0 :=
      hv.mono fun n hn => by
        simp only [κ, w, dite_eq_left hn.2]
        exact ⟨(Classical.choose_spec (Classical.choose_spec (hdec n hn.2))).1,
          (Classical.choose_spec (Classical.choose_spec (hdec n hn.2))).2, hn.1⟩
    have hκ0 : ∀ᶠ n in (𝒰 : Filter ℕ), κ n ≠ 0 := by
      by_contra hne
      have h0 := Ultrafilter.eventually_not.mpr hne
      apply hv0
      filter_upwards [h0, hκw] with n hn hw
      obtain ⟨hw, hvn, hmv⟩ := hw
      rw [not_not] at hn
      have hvw : v n = ε prm (w n) := by rw [hvn, hn]; simp
      exact eq_zero_of_act prm (r' n) n hmv
        (by rw [hvw]; exact act_X_pow_ε_eq_zero prm (mem_Wsub.mp hw).1)
    refine ⟨fun n => aE prm 𝒰 E n + (κ n)⁻¹ • w n, ?_, ?_⟩
    · filter_upwards [fip prm 𝒰 h𝒰 E, hκw] with n hne hw
      exact add_mem_Sset (aE_mem prm 𝒰 hne) (Submodule.smul_mem _ _ hw.1)
    · filter_upwards [hκ0, hκw] with n hk hw
      obtain ⟨-, hvn, hmv⟩ := hw
      have hk' : (κ n : prm.k) ≠ 0 := fun h => hk (Subtype.ext h)
      have : tau prm ^ n + ε prm (aE prm 𝒰 E n + (κ n)⁻¹ • w n) =
          (((κ n)⁻¹ : Cn prm) : prm.k) * v n := by
        have hal : algebraMap (Cn prm) prm.k (κ n)⁻¹ = ((κ n : prm.k))⁻¹ := by rw [map_inv₀]; rfl
        rw [hvn, map_add, map_smul, Algebra.smul_def, hal]
        push_cast
        field_simp
        ring
      rw [this, act_const_mul prm _ ((κ n)⁻¹).property, hmv, mul_zero]
  -- (d) uniqueness
  have hu : ∀ q₁ q₂ : ℕ → (Cn prm)[X],
      (∀ᶠ n in (𝒰 : Filter ℕ), q₁ n ∈ degreeLT (Cn prm) n) →
      (∀ᶠ n in (𝒰 : Filter ℕ), q₂ n ∈ degreeLT (Cn prm) n) →
      (∀ᶠ n in (𝒰 : Filter ℕ), act prm (m' n) (tau prm ^ n + ε prm (q₁ n)) = 0) →
      (∀ᶠ n in (𝒰 : Filter ℕ), act prm (m' n) (tau prm ^ n + ε prm (q₂ n)) = 0) →
      ∀ᶠ n in (𝒰 : Filter ℕ), q₁ n = q₂ n := by
    intro q₁ q₂ h₁ h₂ h₃ h₄
    filter_upwards [h₁, h₂, h₃, h₄] with n h₁ h₂ h₃ h₄
    apply aevalTau_injective (d_tau prm)
    rw [← sub_eq_zero, ← map_sub]
    have he : ε prm (q₁ n - q₂ n) =
        (tau prm ^ n + ε prm (q₁ n)) - (tau prm ^ n + ε prm (q₂ n)) := by
      rw [map_sub]; ring
    refine eq_zero_of_act prm (r' n) n ?_ (act_X_pow_ε_eq_zero prm (Submodule.sub_mem _ h₁ h₂))
    change act prm (m' n) _ = 0
    rw [he, map_sub (act prm (m' n)), h₃, h₄, sub_self]
  -- (e) the germ `q_∅` lies in every `S_E`: contradiction with the bad values
  choose q hqS hqm using hc
  set q₀ := q ∅
  set t := ι prm 𝒰 ((q₀ : ℕ → (Cn prm)[X]) : (𝒰 : Filter ℕ).Germ (Cn prm)[X])
  have h₁ : ∀ᶠ n in (𝒰 : Filter ℕ), q {t} n = q₀ n :=
    hu _ _ ((hqS {t}).mono fun n hn => hn.1) ((hqS ∅).mono fun n hn => hn.1) (hqm {t}) (hqm ∅)
  have hex : ∃ q', ι prm 𝒰 q' = t := ⟨_, rfl⟩
  have hch : Classical.choose hex = ((q₀ : ℕ → (Cn prm)[X]) : (𝒰 : Filter ℕ).Germ (Cn prm)[X]) :=
    ι_injective prm 𝒰 (Classical.choose_spec hex)
  have h₃ : gout 𝒰 (Classical.choose hex) =ᶠ[(𝒰 : Filter ℕ)] q₀ := by
    rw [hch]; exact gout_coe 𝒰 q₀
  obtain ⟨n, hS, h1n, h3n⟩ := ((hqS {t}).and (h₁.and h₃)).exists
  have := hS.2 t (Finset.mem_singleton_self t)
  rw [crep, dite_eq_left hex, h3n, h1n] at this
  exact one_ne_zero (add_eq_left.mp this.symm)

/-- For every non-principal ultrafilter `𝒰` on `ℕ`, the ultrapower
`R_108^ℕ/𝒰` is not a left V-ring. -/
theorem not_P_75_left (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) : ¬ P_75.left (A prm 𝒰) := by
  intro hV
  have h0 := hV (A prm 𝒰 ⧸ I prm 𝒰)
  apply bA_notMem prm 𝒰 h𝒰
  have hmem : Submodule.Quotient.mk (bA prm 𝒰) ∈
      sInf {N : Submodule (A prm 𝒰) (A prm 𝒰 ⧸ I prm 𝒰) | IsCoatom N} := by
    rw [Submodule.mem_sInf]
    intro N hN
    by_contra hbN
    have htop : N ⊔ (A prm 𝒰 ∙ Submodule.Quotient.mk (bA prm 𝒰)) = ⊤ :=
      hN.2 _ (lt_of_le_of_ne le_sup_left fun he =>
        hbN (he ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
      (htop ▸ Submodule.mem_top : (Submodule.Quotient.mk 1 : A prm 𝒰 ⧸ I prm 𝒰) ∈ N ⊔ _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hmN : Submodule.Quotient.mk (1 - r * bA prm 𝒰) ∈ N := by
      rw [← smul_eq_mul, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        ← eq_sub_of_add_eq hyz]
      exact hy
    refine core prm 𝒰 h𝒰 r fun E ⟨r₁, s₁, h₁⟩ => hN.1 ?_
    rw [eq_top_iff]
    intro x _
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hf : (Submodule.Quotient.mk (fE prm 𝒰 E) : A prm 𝒰 ⧸ I prm 𝒰) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨E, rfl⟩)
    have hx : (Submodule.Quotient.mk x' : A prm 𝒰 ⧸ I prm 𝒰) =
        (x' * r₁) • Submodule.Quotient.mk (1 - r * bA prm 𝒰) +
          (x' * s₁) • Submodule.Quotient.mk (fE prm 𝒰 E) := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, ← mul_add,
        h₁, mul_one]
    rw [hx, hf, smul_zero, add_zero]
    exact N.smul_mem _ hmN
  rw [h0, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

end R_101119

end DartLean
