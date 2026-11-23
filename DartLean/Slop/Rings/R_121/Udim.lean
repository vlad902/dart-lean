module

public import DartLean.Slop.Rings.R_121.GlobalDim
public import DartLean.Slop.Injectivity.PCIDuality
public import DartLean.Ring
public import DartLean.Slop.Rings.R_121.Properties

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

/-! # `RING_000121` has uniform dimension `2` on both sides

Goodearl (LNM 734, Example II): `R = S ∗ {1, h}` is a free left `S`-module of rank `2` over the
Noetherian (hence Ore) domain `S`, so `udim R ≤ udim_S (S²) = 2`; and it is not a domain, so
`udim R ≥ 2`.  Here the lower bound is explicit: with `ε = 1 + h` and `y ∈ S`, the left ideals
`R ε = {w + w h}` and `R ε y = {w y + w y⁻¹ h}` meet in `0`, because `w (y − y⁻¹) = 0` forces
`w = 0` in the domain `S`.  The right-hand value follows from the involution of `R_121`
(`P_163_R_121`), an isomorphism `R ≃ Rᵒᵖ`.
-/

namespace R_121

open R_121 R_121 R_121

variable (prm : R_121.Param.{u})

/-- Use the ring structure's semiring on `SA`, so that `Submodule (SA prm) (SA prm)` matches the
`[Ring R]` API of `GoldieDimension`. -/
noncomputable local instance : Semiring (SA prm) := Ring.toSemiring

instance isDomain_S : IsDomain (R_121.S prm) := by
  have : NoZeroDivisors (R_121.S prm) := ⟨fun h => S_mul_eq_zero prm h⟩
  exact NoZeroDivisors.to_isDomain _

/-- The quantum torus `S` is a uniform left module over itself (left Ore). -/
theorem isUniform_S : IsUniformSubmodule (⊤ : Submodule (R_121.S prm) (R_121.S prm)) := by
  have : IsNoetherianRing (R_121.S prm) := R_121.isNoetherianRing_S prm
  have hore : PCIDuality.LeftOre (R_121.S prm) := PCIDuality.leftOre_of_isNoetherianRing
  refine ⟨top_ne_bot, fun K L _ _ hK hL => ?_⟩
  obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨c, hcL, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨s, t, hs0, hst⟩ := hore a c hc0
  intro hbot
  have hmem : s * a ∈ K ⊓ L := ⟨K.smul_mem s haK, hst ▸ L.smul_mem t hcL⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact mul_ne_zero hs0 ha0 hmem

theorem fud_S : HasFiniteUniformDimension (R_121.S prm) (R_121.S prm) := by
  have : IsNoetherianRing (R_121.S prm) := R_121.isNoetherianRing_S prm
  exact hasFiniteUniformDimension_of_isNoetherian

theorem udim_S2 :
    udim (R_121.S prm) (R_121.S prm × R_121.S prm) = 2 := by
  rw [udim_prod (fud_S prm) (fud_S prm), (udim_eq_one_iff (fud_S prm)).mpr (isUniform_S prm),
    one_add_one_eq_two]

theorem fud_S2 : HasFiniteUniformDimension (R_121.S prm) (R_121.S prm × R_121.S prm) :=
  hasFiniteUniformDimension_prod (fud_S prm) (fud_S prm)

/-- The coefficient map `R → S × S`, `f + g h ↦ (f, g)`. -/
noncomputable def φ : SA prm →+ R_121.S prm × R_121.S prm where
  toFun r := (r.coeff 1, r.coeff hTwo)
  map_zero' := by simp
  map_add' a b := by simp [coeff_add]

lemma φ_injective : Function.Injective (φ prm) := by
  intro a b h
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  rw [decompTwo a, decompTwo b, h.1, h.2]

/-- Left multiplication by `s ∈ S` acts coefficientwise. -/
lemma φ_smul (s : R_121.S prm) (r : SA prm) :
    φ prm ((single 1 s : SA prm) * r) = s • φ prm r := by
  have hd := decompTwo r
  generalize r.coeff 1 = f at hd
  generalize r.coeff hTwo = g at hd
  subst hd
  have : (single 1 s : SA prm) * (single 1 f + single hTwo g) =
      single 1 (s * f) + single hTwo (s * g) := by
    simp only [mul_add, single_mul_single, one_mul, one_smul]
  rw [this]
  simp [φ]

/-- The image of a left ideal of `R` under `φ`, as an `S`-submodule of `S × S`. -/
noncomputable def push (A : Submodule (SA prm) (SA prm)) :
    Submodule (R_121.S prm) (R_121.S prm × R_121.S prm) where
  carrier := φ prm '' A
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, A.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, A.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro s _ ⟨a, ha, rfl⟩
    exact ⟨single 1 s * a, A.smul_mem _ ha, φ_smul prm s a⟩

lemma push_mono {A B : Submodule (SA prm) (SA prm)} (h : A ≤ B) : push prm A ≤ push prm B := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, h ha, rfl⟩

lemma push_ne_bot {A : Submodule (SA prm) (SA prm)} (h : A ≠ ⊥) : push prm A ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  intro hb
  have : φ prm a ∈ push prm A := ⟨a, ha, rfl⟩
  rw [hb, Submodule.mem_bot] at this
  exact ha0 (φ_injective prm (this.trans (map_zero _).symm))

lemma push_disjoint {A B : Submodule (SA prm) (SA prm)} (h : Disjoint A B) :
    Disjoint (push prm A) (push prm B) := by
  rw [Submodule.disjoint_def] at h ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have hab' : b = a := φ_injective prm hab
  subst hab'
  rw [h b ha hb, map_zero]

lemma push_chain : ∀ {n : ℕ} {A : Submodule (SA prm) (SA prm)},
    HasIndepChain n A → HasIndepChain n (push prm A) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    rintro A ⟨V, W, hV0, hVA, hWA, hd, hW⟩
    exact ⟨push prm V, push prm W, push_ne_bot prm hV0, push_mono prm hVA, push_mono prm hWA,
      push_disjoint prm hd, ih hW⟩

theorem fud_R : HasFiniteUniformDimension (SA prm) (SA prm) := by
  have : IsNoetherianRing (SA prm) := P_64_left_R_121 prm
  exact hasFiniteUniformDimension_of_isNoetherian

theorem udim_le_two : udim (SA prm) (SA prm) ≤ 2 := by
  obtain ⟨n, E, hn, hE, -⟩ := exists_isUniformSum_udim (fud_R prm)
  rw [hn]
  by_contra hlt
  have h3 : HasIndepChain 3 (⊤ : Submodule (SA prm) (SA prm)) :=
    (hE.hasIndepChain.mono le_top).of_le (m := 3) (by norm_cast at hlt; omega)
  have := hasIndepChain_le_udim ((push_chain prm h3).mono le_top)
  rw [udim_S2] at this
  exact absurd this (by norm_num)

/-- `y ∈ S`, as an element of `R`. -/
noncomputable abbrev yR : SA prm := single 1 (R_121.Sy prm)

lemma Sy_sub_ne_zero : R_121.Sy prm - R_121.hInv prm (R_121.Sy prm) ≠ 0 := by
  rw [R_121.hInv_Sy, R_121.Sy]
  intro h
  have h1 := congrArg (fun s : R_121.S prm => (s.coeff 1).coeff (ofAdd (1 : ℤ))) h
  have hne : (ofAdd (1 : ℤ) : Multiplicative ℤ)⁻¹ ≠ ofAdd 1 := by decide
  simp [QuantumTorus.Y, coeff_sub, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    hne] at h1

lemma eps_yR (w : R_121.S prm) :
    (single 1 w + single hTwo w : SA prm) * yR prm =
      single 1 (w * R_121.Sy prm) + single hTwo (w * R_121.hInv prm (R_121.Sy prm)) := by
  simp only [yR, add_mul, single_mul_single, one_smul, mul_one, smul_h]

theorem two_le_udim : 2 ≤ udim (SA prm) (SA prm) := by
  suffices h : HasIndepChain 2 (⊤ : Submodule (SA prm) (SA prm)) by
    exact_mod_cast hasIndepChain_le_udim h
  set V : Submodule (SA prm) (SA prm) := Submodule.span (SA prm) {eps prm}
  set W : Submodule (SA prm) (SA prm) := Submodule.span (SA prm) {eps prm * yR prm}
  have hε : eps prm ≠ 0 := by
    intro h
    have := congrArg (fun t : SA prm => t.coeff 1) h
    simp only [coeff_one_add, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  have hεy : eps prm * yR prm ≠ 0 := by
    intro h
    have hx := eps_yR prm 1
    rw [h] at hx
    have := congrArg (fun t : SA prm => t.coeff 1) hx
    simp only [coeff_one_add, one_mul, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    have h0 : R_121.Sy prm ≠ 0 := by
      intro h0
      have := Sy_sub_ne_zero prm
      rw [h0, map_zero, sub_zero] at this
      exact this rfl
    exact h0 this.symm
  refine ⟨V, W, ?_, le_top, le_top, ?_, hasIndepChain_one_iff.mpr ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]; exact hε
  · rw [Submodule.disjoint_def]
    intro x hxV hxW
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxV
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxW
    have hda := decompTwo a
    have hdb := decompTwo b
    generalize a.coeff 1 = f at hda
    generalize a.coeff hTwo = g at hda
    generalize b.coeff 1 = f' at hdb
    generalize b.coeff hTwo = g' at hdb
    subst hda hdb
    simp only [smul_eq_mul] at hb ⊢
    rw [← mul_assoc, mul_eps, eps_yR, mul_eps] at hb
    rw [mul_eps]
    have h1 := congrArg (fun t : SA prm => t.coeff 1) hb
    have h2 := congrArg (fun t : SA prm => t.coeff hTwo) hb
    simp only [coeff_one_add, coeff_hTwo_add] at h1 h2
    have hw : (f' + g') * (R_121.Sy prm - R_121.hInv prm (R_121.Sy prm)) = 0 := by
      rw [mul_sub, h1, h2, sub_self]
    have hw0 : f' + g' = 0 := (mul_eq_zero.mp hw).resolve_right (Sy_sub_ne_zero prm)
    rw [← h1, hw0, zero_mul, single_zero, single_zero, add_zero]
  · rw [Ne, Submodule.span_singleton_eq_bot]; exact hεy

/-! ## Nilpotents are square-zero

If `r ∈ R` is nilpotent of index `n ≥ 3`, then `c = r^{n-3}`, `b = c r`, `a = b r` are left
`S`-independent (multiply a relation on the right by `r²`, then by `r`, and use that `R` is a
torsion-free left `S`-module), giving three independent cyclic `S`-submodules of `R ≅ S²`, which
has uniform dimension `2`. -/

lemma eq_zero_of_single_mul (s : R_121.S prm) {z : SA prm} (hz : z ≠ 0)
    (h : (single 1 s : SA prm) * z = 0) : s = 0 := by
  have h1 := φ_smul prm s z
  rw [h, map_zero] at h1
  have hφ : φ prm z ≠ 0 := fun h0 => hz (φ_injective prm (h0.trans (map_zero _).symm))
  by_contra hs
  apply hφ
  have h1' := congrArg Prod.fst h1
  have h2' := congrArg Prod.snd h1
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2'
  exact Prod.ext ((mul_eq_zero.mp h1'.symm).resolve_left hs)
    ((mul_eq_zero.mp h2'.symm).resolve_left hs)

lemma mem_span_φ {v : SA prm} {x : R_121.S prm × R_121.S prm}
    (hx : x ∈ Submodule.span (R_121.S prm) {φ prm v}) :
    ∃ s : R_121.S prm, x = φ prm ((single 1 s : SA prm) * v) := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨s, (φ_smul prm s v).symm⟩

lemma span_φ_ne_bot {v : SA prm} (hv : v ≠ 0) :
    Submodule.span (R_121.S prm) {φ prm v} ≠ ⊥ := by
  rw [Ne, Submodule.span_singleton_eq_bot]
  exact fun h0 => hv (φ_injective prm (h0.trans (map_zero _).symm))

theorem mul_self_eq_zero_of_isNilpotent {r : SA prm} (hr : IsNilpotent r) : r * r = 0 := by
  classical
  by_contra hrr
  have hex : ∃ n, r ^ n = 0 := hr
  set n := Nat.find hex with hn
  have hrn : r ^ n = 0 := Nat.find_spec hex
  have hmin : ∀ m < n, r ^ m ≠ 0 := fun m hm => Nat.find_min hex hm
  have hn3 : 3 ≤ n := by
    by_contra h3
    interval_cases hnn : n
    · rw [pow_zero] at hrn; exact one_ne_zero hrn
    · exact hrr (by rw [pow_one] at hrn; rw [hrn, zero_mul])
    · exact hrr (by rw [← pow_two]; exact hrn)
  set c := r ^ (n - 3)
  set b := c * r
  set a := b * r
  have ha : a ≠ 0 := by
    have : a = r ^ (n - 1) := by
      simp only [a, b, c, ← pow_succ]; congr 1; omega
    rw [this]; exact hmin _ (by omega)
  have har : a * r = 0 := by
    have : a * r = r ^ n := by
      simp only [a, b, c, ← pow_succ]; congr 1; omega
    rw [this, hrn]
  have hb : b ≠ 0 := fun h => ha (by simp [a, h])
  have hc : c ≠ 0 := fun h => hb (by simp [b, h])
  have hchain : HasIndepChain 3 (⊤ : Submodule (R_121.S prm) (R_121.S prm × R_121.S prm)) := by
    refine ⟨Submodule.span _ {φ prm c},
      Submodule.span _ {φ prm b} ⊔ Submodule.span _ {φ prm a}, span_φ_ne_bot prm hc, le_top,
      le_top, ?_, ⟨Submodule.span _ {φ prm b}, Submodule.span _ {φ prm a},
        span_φ_ne_bot prm hb, le_sup_left, le_sup_right, ?_,
        hasIndepChain_one_iff.mpr (span_φ_ne_bot prm ha)⟩⟩
    · rw [Submodule.disjoint_def]
      intro x hxc hxba
      obtain ⟨s, rfl⟩ := mem_span_φ prm hxc
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxba
      obtain ⟨t, rfl⟩ := mem_span_φ prm hy
      obtain ⟨w, rfl⟩ := mem_span_φ prm hz
      rw [← map_add] at hyz
      have heq := congrArg (· * (r * r)) (φ_injective prm hyz)
      simp only [add_mul, mul_assoc] at heq
      have hb2 : b * (r * r) = 0 := by rw [← mul_assoc, show b * r = a from rfl, har]
      have ha2 : a * (r * r) = 0 := by rw [← mul_assoc, har, zero_mul]
      have hc2 : c * (r * r) = a := by rw [← mul_assoc]
      rw [hb2, ha2, hc2, mul_zero, mul_zero, add_zero] at heq
      replace heq := heq.symm
      rw [eq_zero_of_single_mul prm s ha heq, single_zero, zero_mul, map_zero]
    · rw [Submodule.disjoint_def]
      intro x hxb hxa
      obtain ⟨t, rfl⟩ := mem_span_φ prm hxb
      obtain ⟨w, hw⟩ := mem_span_φ prm hxa
      have heq := congrArg (· * r) (φ_injective prm hw)
      simp only [mul_assoc, har, mul_zero, show b * r = a from rfl] at heq
      rw [eq_zero_of_single_mul prm t ha heq, single_zero, zero_mul, map_zero]
  have := hasIndepChain_le_udim hchain
  rw [udim_S2] at this
  exact absurd this (by norm_num)

theorem mem_nilpotents_iff (x : R_121 prm) : x ∈ nilpotents (R_121 prm) ↔ x * x = 0 :=
  ⟨fun h => mul_self_eq_zero_of_isNilpotent prm h, fun h => ⟨2, by rw [pow_two, h]⟩⟩

theorem udim_eq_two : udim (R_121 prm) (R_121 prm) = 2 :=
  le_antisymm (udim_le_two prm) (two_le_udim prm)

end R_121

end DartLean
