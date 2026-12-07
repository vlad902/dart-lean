module

public import DartLean.Slop.QuasiFrobenius.SemiprimaryLayerDual
public import DartLean.Slop.RingProperties.P_106.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

/-! # Local left IN rings: the socle line and full multiplication duals of radical layers

Left-handed (left ideals); DaRT's right IN rules apply this to `Rᵐᵒᵖ`.

* `LocalINFullDual.inf_ne_bot`: in a local left IN ring two nonzero left ideals meet.
* `LocalINFullDual.exists_eq_mul`: hence every `z` with `J z = 0` lies in `R s₀`, for any fixed
  nonzero `s₀` with `J s₀ = 0`; this gives a `SemiprimaryLayerDual.Setting`.
* `LocalINFullDual.theta_surjective` (**R2a**): on a radical layer of rank `> 1`, every functional
  is a multiplication functional `θ m`.  Left IN splits `m = b + c` along the lifts of a
  hyperplane and a complementary line, so the image of `θ` contains every `h` with `h u = 1`
  once it contains one such `g`; additive closure and a second normalized vector `u + w`,
  `w ∈ ker g`, give everything.
-/

universe u

namespace DartLean

namespace LocalINFullDual

open SemiprimaryLayerDual

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- In a local left IN ring two nonzero left ideals meet nontrivially. -/
theorem inf_ne_bot (h106 : P_106.left R) {B C : Ideal R} (hB : B ≠ ⊥) (hC : C ≠ ⊥) :
    B ⊓ C ≠ ⊥ := by
  intro hBC
  obtain ⟨b, c, hb, hc, h1⟩ := (h106 B C 1).mp fun x hx => by
    rw [hBC, Ideal.mem_bot] at hx
    rw [hx, zero_mul]
  have hbu : ¬ IsUnit b := fun hu => hB (eq_bot_iff.mpr fun x hx =>
    (Ideal.mem_bot).mpr (hu.mul_left_eq_zero.mp (hb x hx)))
  have hcu : ¬ IsUnit c := fun hu => hC (eq_bot_iff.mpr fun x hx =>
    (Ideal.mem_bot).mpr (hu.mul_left_eq_zero.mp (hc x hx)))
  have : b + c ∈ Ring.jacobson R := add_mem (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hbu) (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hcu)
  rw [← h1, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit] at this
  exact this isUnit_one

/-- **Unique socle line.**  In a local left IN ring, `J z = 0` and `s₀ ≠ 0` give `z ∈ R s₀`. -/
theorem exists_eq_mul (h106 : P_106.left R) {s₀ : R} (hs0 : s₀ ≠ 0) {z : R}
    (hz : ∀ j ∈ Ring.jacobson R, j * z = 0) : ∃ t : R, z = t * s₀ := by
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, zero_mul]⟩
  have hne : ∀ v : R, v ≠ 0 → Ideal.span ({v} : Set R) ≠ ⊥ := fun v hv hc =>
    hv (Ideal.span_singleton_eq_bot.mp hc)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (inf_ne_bot h106 (hne s₀ hs0) (hne z hz0))
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).2
  have hu : IsUnit q := by
    by_contra hn
    exact hw0 (by rw [← hq, hz q (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hn)])
  obtain ⟨v, rfl⟩ := hu
  refine ⟨↑v⁻¹ * p, ?_⟩
  calc z = ↑v⁻¹ * (↑v * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑v⁻¹ * p * s₀ := by rw [hq, ← hp, mul_assoc]

/-- The setting of `SemiprimaryLayerDual` for a local left IN ring with nilpotent radical. -/
noncomputable def setting (hJ : IsNilpotent (Ring.jacobson R)) (h106 : P_106.left R) :
    Setting R :=
  let h := exists_socle hJ
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2, fun _ hz =>
    exists_eq_mul h106 h.choose_spec.1 hz⟩

/-- The lift to `J^k` of the kernel of a functional on the `k`-th layer, a left ideal. -/
def kerLift {k : ℕ} (φ : Layer R k →ₗ[K R] K R) : Ideal R where
  carrier := {y | ∃ h : y ∈ Jp R k, φ (Submodule.Quotient.mk ⟨y, h⟩) = 0}
  add_mem' := by
    rintro y y' ⟨h, hy⟩ ⟨h', hy'⟩
    refine ⟨add_mem h h', ?_⟩
    have : (Submodule.Quotient.mk (⟨y + y', add_mem h h'⟩ : Jp R k) : Layer R k) =
        Submodule.Quotient.mk ⟨y, h⟩ + Submodule.Quotient.mk ⟨y', h'⟩ := rfl
    rw [this, map_add, hy, hy', add_zero]
  zero_mem' := ⟨zero_mem _, by
    have : (Submodule.Quotient.mk (⟨0, zero_mem _⟩ : Jp R k) : Layer R k) = 0 := rfl
    rw [this, map_zero]⟩
  smul_mem' := by
    rintro c y ⟨h, hy⟩
    refine ⟨Submodule.smul_mem _ c h, ?_⟩
    have : (Submodule.Quotient.mk (⟨c • y, Submodule.smul_mem _ c h⟩ : Jp R k) :
        Layer R k) = (Ideal.Quotient.mk _ c : K R) • Submodule.Quotient.mk ⟨y, h⟩ := rfl
    rw [this, map_smul, hy, smul_zero]

omit [IsLocalRing R] in
theorem Jp_succ_le_kerLift {k : ℕ} (φ : Layer R k →ₗ[K R] K R) :
    Jp R (k + 1) ≤ kerLift φ := fun x hx => ⟨Jp_succ_le k hx, by
  rw [(Submodule.Quotient.mk_eq_zero _).mpr (show (⟨x, Jp_succ_le k hx⟩ : Jp R k) ∈ sub R k
    from hx), map_zero]⟩

omit [IsLocalRing R] in
/-- A functional vanishing on `ker h` with value `1` at `u`, where `h u = 1`, is `h`. -/
theorem eq_of_ker {V : Type*} [AddCommGroup V] [Module (K R) V] {f h : V →ₗ[K R] K R} {u : V}
    (hu : h u = 1) (hfu : f u = 1) (hker : ∀ v, h v = 0 → f v = 0) : f = h := by
  refine LinearMap.ext fun v => ?_
  have h0 : h (v - h v • u) = 0 := by rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
  have := hker _ h0
  rw [map_sub, map_smul, hfu, smul_eq_mul, mul_one, sub_eq_zero] at this
  exact this

namespace Setting'

variable (σ : Setting R)

/-- **Key step of R2a.**  If `θ m₀ u = 1` and `h u = 1` then `h` is a multiplication functional:
split `m₀ = b + c` by left IN along `kerLift h` and `R x_u + J^(k+1)`, whose meet is `J^(k+1)`;
then `θ b = h`. -/
theorem exists_theta_eq (h106 : P_106.left R) {k : ℕ} (m₀ : C R k) {x : Jp R k}
    (hg : σ.theta m₀ (Submodule.Quotient.mk x) = 1) (h : Layer R k →ₗ[K R] K R)
    (hh : h (Submodule.Quotient.mk x) = 1) : ∃ m : C R k, σ.theta m = h := by
  let Y : Ideal R := Ideal.span {x.val} ⊔ Jp R (k + 1)
  have hmeet : ∀ z ∈ kerLift h ⊓ Y, z * m₀.val = 0 := by
    intro z hz
    obtain ⟨⟨hzJ, hzh⟩, hzY⟩ := Submodule.mem_inf.mp hz
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hzY
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have hqJ : q ∈ Jp R k := Jp_succ_le k hq
    have hsplit : (Submodule.Quotient.mk ⟨a * x.val + q, hzJ⟩ : Layer R k) =
        (Ideal.Quotient.mk _ a : K R) • Submodule.Quotient.mk x +
          Submodule.Quotient.mk ⟨q, hqJ⟩ := rfl
    rw [hsplit, (Submodule.Quotient.mk_eq_zero _).mpr (show (⟨q, hqJ⟩ : Jp R k) ∈ sub R k
      from hq), add_zero, map_smul, hh, smul_eq_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem]
      at hzh
    exact m₀.property _ (add_mem (mul_mem_Jp_succ hzh x.property) hq)
  obtain ⟨b, c, hb, hc, hbc⟩ := (h106 (kerLift h) Y m₀.val).mp hmeet
  have hbC : b ∈ C R k := fun z hz => hb z (Jp_succ_le_kerLift h hz)
  have hcC : c ∈ C R k := fun z hz => hc z (Submodule.mem_sup_right hz)
  refine ⟨⟨b, hbC⟩, eq_of_ker hh ?_ fun v hv => ?_⟩
  · have hsum : m₀ = ⟨b, hbC⟩ + ⟨c, hcC⟩ := Subtype.ext hbc
    have hc0 : σ.theta ⟨c, hcC⟩ (Submodule.Quotient.mk x) = 0 := by
      rw [σ.theta_apply, hc x.val (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)),
        coord_zero σ.hs0]
    rw [hsum, σ.theta_add, LinearMap.add_apply, hc0, add_zero] at hg
    exact hg
  · induction v using Submodule.Quotient.induction_on with
    | H z =>
      rw [σ.theta_apply, hb z.val ⟨z.property, hv⟩, coord_zero σ.hs0]

/-- **R2a: the multiplication dual is full.**  On a radical layer of rank `> 1` of a local left
IN, left dual ring, every functional is `θ m`. -/
theorem theta_surjective (h106 : P_106.left R) (h91 : P_91.left R) {k : ℕ}
    (hk : 1 < Module.rank (K R) (Layer R k)) (φ : Layer R k →ₗ[K R] K R) :
    ∃ m : C R k, σ.theta m = φ := by
  set I := (σ.thetaHom k).range
  change φ ∈ I
  -- a nonzero functional in the image
  have hL : Nontrivial (Layer R k) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hk
    exact absurd hk (not_lt.mpr zero_le)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Layer R k)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero (K R) hv₀
  obtain ⟨m₀, c₀, hψc⟩ := σ.exists_theta h91 ψ
  set g := σ.theta m₀
  have hg0 : ∃ u, g u ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ (by rw [hψc, LinearMap.smul_apply, h, smul_zero])
  obtain ⟨u₀, hu₀⟩ := hg0
  set u := (g u₀)⁻¹ • u₀
  have hgu : g u = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  have hgI : g ∈ I := ⟨m₀, rfl⟩
  -- every functional with value `1` at a vector where `g` is `1` is in the image
  have hS : ∀ u' : Layer R k, g u' = 1 → ∀ h : Layer R k →ₗ[K R] K R, h u' = 1 → h ∈ I := by
    intro u' hgu' h hhu'
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u'
    obtain ⟨m, hm⟩ := exists_theta_eq σ h106 m₀ hgu' h hhu'
    exact ⟨m, hm⟩
  have hZ : ∀ u' : Layer R k, g u' = 1 → ∀ f : Layer R k →ₗ[K R] K R, f u' = 0 → f ∈ I := by
    intro u' hgu' f hfu'
    have h1 : f + g ∈ I := hS u' hgu' _ (by rw [LinearMap.add_apply, hfu', hgu', zero_add])
    have := I.sub_mem h1 hgI
    rwa [add_sub_cancel_right] at this
  -- a second normalized vector
  obtain ⟨w, hw0, hgw⟩ : ∃ w, w ≠ 0 ∧ g w = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      by_contra hne
      exact h w hne hw
    have := LinearMap.rank_le_of_injective g hinj
    rw [Module.rank_self] at this
    exact (hk.trans_le this).false
  set u' := u + w
  have hgu' : g u' = 1 := by rw [map_add, hgu, hgw, add_zero]
  obtain ⟨p₀, hp₀⟩ := Module.Projective.exists_dual_ne_zero (K R) hw0
  set p : Layer R k →ₗ[K R] K R := MulOpposite.op (p₀ w)⁻¹ • p₀
  have hpw : p w = 1 := by
    rw [LinearMap.smul_apply, op_smul_eq_mul, mul_inv_cancel₀ hp₀]
  set f₁ : Layer R k →ₗ[K R] K R := MulOpposite.op (φ u') • (p - MulOpposite.op (p u) • g)
  have hf₁u : f₁ u = 0 := by
    simp only [f₁, LinearMap.smul_apply, LinearMap.sub_apply, op_smul_eq_mul, hgu, one_mul,
      sub_self, zero_mul]
  have hf₁u' : f₁ u' = φ u' := by
    simp only [f₁, u', LinearMap.smul_apply, LinearMap.sub_apply, op_smul_eq_mul, map_add, hgu,
      hgw, hpw, one_mul]
    simp
  have h1 : f₁ ∈ I := hZ u hgu f₁ hf₁u
  have h2 : φ - f₁ ∈ I := hZ u' hgu' _ (by rw [LinearMap.sub_apply, hf₁u', sub_self])
  have := I.add_mem h1 h2
  rwa [add_sub_cancel] at this

end Setting'

/-! ### S1c, R2b: cardinality of the residue division ring -/

/-- A `K`-space of rank `≤ κ` (infinite) has at most `max #K κ` elements. -/
theorem mk_layer_le {k : ℕ} {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Module.rank (K R) (Layer R k) ≤ κ) : Cardinal.mk (Layer R k) ≤ max (Cardinal.mk (K R)) κ := by
  classical
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := K R) (M := Layer R k)
  rw [b.repr.toEquiv.cardinal_eq]
  have h1 : Cardinal.mk (ι →₀ K R) ≤ Cardinal.mk (List (ι × K R)) :=
    Cardinal.mk_le_of_injective (f := fun f => f.graph.toList) fun f g h =>
      Finsupp.graph_injective _ _ (by simpa using congrArg List.toFinset h)
  refine h1.trans ((Cardinal.mk_list_le_max _).trans (max_le (hκ.trans (le_max_right _ _)) ?_))
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, b.mk_eq_rank'']
  calc Module.rank (K R) (Layer R k) * Cardinal.mk (K R)
      ≤ max κ (Cardinal.mk (K R)) * max κ (Cardinal.mk (K R)) :=
        mul_le_mul' (hL.trans (le_max_left _ _)) (le_max_right _ _)
    _ = max κ (Cardinal.mk (K R)) := Cardinal.mul_eq_self (hκ.trans (le_max_left _ _))
    _ = max (Cardinal.mk (K R)) κ := max_comm _ _

/-- **S1c.**  If `J^n = 0` and every layer has rank `≤ κ` (infinite), `#R ≤ max #K κ`. -/
theorem mk_le_max {n : ℕ} (hn : Jp R n = ⊥) {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hL : ∀ i, Module.rank (K R) (Layer R i) ≤ κ) : Cardinal.mk R ≤ max (Cardinal.mk (K R)) κ := by
  have hM : Cardinal.aleph0 ≤ max (Cardinal.mk (K R)) κ := hκ.trans (le_max_right _ _)
  have key : ∀ d i, n ≤ i + d → Cardinal.mk (Jp R i) ≤ max (Cardinal.mk (K R)) κ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hb : Jp R i = ⊥ := le_bot_iff.mp (hn ▸ Jp_antitone (by omega))
      have : Subsingleton (Jp R i) :=
        ⟨fun x y => Subtype.ext (by
          have hx : x.val ∈ (⊥ : Ideal R) := hb ▸ x.property
          have hy : y.val ∈ (⊥ : Ideal R) := hb ▸ y.property
          rw [Ideal.mem_bot] at hx hy
          rw [hx, hy])⟩
      exact (Cardinal.le_one_iff_subsingleton.mpr this).trans (Cardinal.one_le_aleph0.trans hM)
    | succ d ih =>
      intro i hi
      have hsub : Cardinal.mk (sub R i) ≤ max (Cardinal.mk (K R)) κ := by
        exact (Cardinal.mk_congr (Submodule.comapSubtypeEquivOfLe (Jp_succ_le i)).toEquiv).le.trans
          (ih (i + 1) (by omega))
      let sec := Function.surjInv (Submodule.Quotient.mk_surjective (sub R i))
      have hsec : ∀ v, Submodule.Quotient.mk (sec v) = v :=
        Function.surjInv_eq (Submodule.Quotient.mk_surjective (sub R i))
      have hmem : ∀ x : Jp R i, x - sec (Submodule.Quotient.mk x) ∈ sub R i := fun x => by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec, sub_self]
      let f : Jp R i → Layer R i × sub R i := fun x =>
        (Submodule.Quotient.mk x, ⟨_, hmem x⟩)
      have hf : Function.Injective f := by
        intro x y hxy
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hxy
        rw [hxy.1] at hxy
        exact sub_left_inj.mp hxy.2
      refine (Cardinal.mk_le_of_injective hf).trans ?_
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact (mul_le_mul' (mk_layer_le hκ (hL i)) hsub).trans (Cardinal.mul_eq_self hM).le
  have htop : Jp R 0 = ⊤ := by rw [Jp, Submodule.pow_zero, Ideal.one_eq_top]
  refine (Cardinal.mk_le_of_injective (f := fun r : R => (⟨r, htop ▸ Submodule.mem_top⟩ : Jp R 0))
    fun x y h => congrArg Subtype.val h).trans (key n 0 (by omega))

namespace Setting'

/-- **R2b.**  In a local left IN, left dual ring with `J^n = 0`, if a layer attains the maximal
rank `κ` (infinite), then `κ < #K`: `κ < dim L* = #L*` (Erdős–Kaplansky), and `θ` maps `C ⊆ R`
onto `L*`, while `#R ≤ max #K κ`. -/
theorem lt_mk_K (σ : Setting R) (h106 : P_106.left R) (h91 : P_91.left R) {n : ℕ} (hn : Jp R n = ⊥)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hL : ∀ i, Module.rank (K R) (Layer R i) ≤ κ)
    {k : ℕ} (hk : Module.rank (K R) (Layer R k) = κ) : κ < Cardinal.mk (K R) := by
  have hk' : Cardinal.aleph0 ≤ Module.rank (K R) (Layer R k) := hk ▸ hκ
  have h1 := rank_lt_rank_dual' hk'
  rw [rank_dual_eq_card_dual_of_aleph0_le_rank' hk', hk] at h1
  have hsurj : Function.Surjective (σ.thetaHom k) := fun φ =>
    theta_surjective σ h106 h91 ((Cardinal.one_lt_aleph0).trans_le hk') φ
  have h2 : Cardinal.mk (Layer R k →ₗ[K R] K R) ≤ Cardinal.mk R :=
    (Cardinal.mk_le_of_surjective hsurj).trans (Cardinal.mk_subtype_le _)
  have h3 := h1.trans_le (h2.trans (mk_le_max hn hκ hL))
  rcases le_total (Cardinal.mk (K R)) κ with h | h
  · rw [max_eq_right h] at h3
    exact absurd h3 (lt_irrefl κ)
  · rwa [max_eq_left h] at h3

end Setting'

end LocalINFullDual

end DartLean
