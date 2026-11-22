module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Right Ore principal left ideal domains (Beauregard 1988, mirrored)

R. A. Beauregard, *Left Ore principal right ideal domains*, Proc. Amer. Math. Soc. 102 (1988)
459–462, read in the opposite ring.  Throughout, `D` is a domain whose **left** ideals are
principal (`IsPrincipalIdealRing D`) and which is **right Ore** (`RightOre D`); the goal is
`IsPrincipalIdealRing Dᵐᵒᵖ` (every right ideal principal).  `a ∣ b` means `b ∈ aD`.

* `exists_gcd`, `exists_gen_pair`, `exists_lcm`: right Bézout and right lcm (2-fir symmetry,
  by trivializing the relation `a y₁ = b y₂` on the left).
* `exists_min_dvd`: left Noetherian ⟹ DCC on principal right ideals above a fixed `a ≠ 0`.
* `IsFin a` (`D ⧸ Da` Artinian), `exists_max_dvd_of_isFin` / `isFin_of_acc` (ACC on principal
  right ideals above `a`), `isFin_mul`.
* `exists_gen_right_of_isFin` (**Prop. 1**): a right ideal with a nonzero finite element is
  principal.
* `exists_rightAnn` (bound of an atom on the right: Cohn, FIR Thm 6.2.1), `isInv_of_dvd_mul`
  (`aD` two-sided ⟹ `aD = Da`), `exists_fin_inv` (**Thm 12, weak form**: every nonzero two-sided
  ideal contains a nonzero finite invariant element).  The step `core (Dp) ⊆ pD` uses only that
  the left Noetherian ring `D / T` is Dedekind-finite; Cohn's Prop. 6.2 (*Right principal Bezout
  domains*, 1987), which Beauregard uses, is not needed.
* `isPrincipalIdealRing_op_of_rightBounded` / `_of_leftBounded` (**Cor. 6 / Cor. 13**),
  `rightBounded_of_atom` (atoms with `pD` two-sided ⟹ right bounded).
* DaRT bridges: `rightOre_of_P_94_right`, `rightOre_of_P_104_right`, `rightOre_of_rightBounded`,
  `leftBounded_of_P_79_left`, `rightBounded_of_P_79_right`, `atom_dvd_of_P_96_right`.
-/

namespace DartLean.BeauregardPRI

variable {D : Type*} [Ring D]

/-- `D` is right Ore in elementwise form: nonzero elements have a nonzero common right multiple
(the right cofactor `x` is nonzero). -/
def RightOre (D : Type*) [Ring D] : Prop :=
  ∀ a b : D, a ≠ 0 → b ≠ 0 → ∃ x y : D, x ≠ 0 ∧ a * x = b * y

section Domain

variable [IsDomain D]

theorem mul_eq_one_comm' {x y : D} (h : x * y = 1) : y * x = 1 := mul_eq_one_comm.mp h

theorem eq_one_of_mul_left {x y : D} (hy : y ≠ 0) (h : x * y = y) : x = 1 := by
  have : x * y = 1 * y := by rw [one_mul, h]
  exact mul_right_cancel₀ hy this

theorem eq_one_of_mul_right {x y : D} (hy : y ≠ 0) (h : y * x = y) : x = 1 := by
  have : y * x = y * 1 := by rw [mul_one, h]
  exact mul_left_cancel₀ hy this

variable [IsPrincipalIdealRing D]

omit [IsDomain D] in
theorem exists_gen (I : Ideal D) : ∃ g : D, I = Ideal.span {g} :=
  (IsPrincipalIdealRing.principal I).principal

/-- **Right Bézout** (left PID + right Ore domain): `aD + bD = dD`. This is the left-right
symmetry of 2-firs, proved by trivializing the relation `a y₁ = b y₂` via the left side. -/
theorem exists_gcd (hore : RightOre D) (a b : D) :
    ∃ d u v : D, d = a * u + b * v ∧ d ∣ a ∧ d ∣ b := by
  by_cases ha : a = 0
  · exact ⟨b, 0, 1, by simp, by simp [ha], dvd_rfl⟩
  by_cases hb : b = 0
  · exact ⟨a, 1, 0, by simp, dvd_rfl, by simp [hb]⟩
  obtain ⟨y₁, y₂, hy₁, hy⟩ := hore a b ha hb
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl; rw [mul_zero] at hy; exact hy₁ ((mul_eq_zero.mp hy).resolve_left ha)
  obtain ⟨d₀, hd₀⟩ := exists_gen (Ideal.span {y₁, y₂} : Ideal D)
  have h1 : y₁ ∈ Ideal.span {d₀} := hd₀ ▸ Ideal.subset_span (by simp)
  have h2 : y₂ ∈ Ideal.span {d₀} := hd₀ ▸ Ideal.subset_span (by simp)
  have h0 : d₀ ∈ Ideal.span {y₁, y₂} := hd₀ ▸ Ideal.mem_span_singleton_self d₀
  obtain ⟨y₁', rfl⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨y₂', rfl⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h0
  have hd0 : d₀ ≠ 0 := by rintro rfl; simp at hy₁
  have hy₁' : y₁' ≠ 0 := by rintro rfl; simp at hy₁
  have hy₂' : y₂' ≠ 0 := by rintro rfl; simp at hy₂
  have huv' : u * y₁' + v * y₂' = 1 :=
    eq_one_of_mul_left hd0 (by rw [add_mul, mul_assoc, mul_assoc, huv])
  have hrel : a * y₁' = b * y₂' :=
    mul_right_cancel₀ hd0 (by rw [mul_assoc, mul_assoc, hy])
  obtain ⟨m, hm⟩ := exists_gen (Ideal.span {y₁'} ⊓ Ideal.span {y₂'} : Ideal D)
  have hmm : m ∈ Ideal.span {y₁'} ⊓ Ideal.span {y₂'} := hm ▸ Ideal.mem_span_singleton_self m
  have hm1 : m ∈ Ideal.span {y₁'} := (Submodule.mem_inf.mp hmm).1
  have hm2 : m ∈ Ideal.span {y₂'} := (Submodule.mem_inf.mp hmm).2
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton'.mp hm2
  -- the left kernel of the column `(y₁', y₂')` is generated by `(w, -z')`
  have hker : ∀ α β : D, α * y₁' + β * y₂' = 0 → ∃ γ, α = γ * w ∧ β = γ * -z' := by
    intro α β h
    have hmem : α * y₁' ∈ Ideal.span {y₁'} ⊓ Ideal.span {y₂'} := by
      refine ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
      have : α * y₁' = (-β) * y₂' := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [hm] at hmem
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨γ, mul_right_cancel₀ hy₁' (by rw [← hγ, ← hw, mul_assoc]), ?_⟩
    have hb' : β * y₂' = -(α * y₁') := eq_neg_of_add_eq_zero_right h
    apply mul_right_cancel₀ hy₂'
    rw [hb', ← hγ, ← hz', mul_neg, neg_mul, mul_assoc]
  obtain ⟨γ₁, e1, e2⟩ := hker (1 - y₁' * u) (-(y₁' * v)) (by
    calc _ = y₁' - y₁' * (u * y₁' + v * y₂') := by noncomm_ring
      _ = 0 := by rw [huv', mul_one, sub_self])
  obtain ⟨γ₂, e3, e4⟩ := hker (-(y₂' * u)) (1 - y₂' * v) (by
    calc _ = y₂' - y₂' * (u * y₁' + v * y₂') := by noncomm_ring
      _ = 0 := by rw [huv', mul_one, sub_self])
  refine ⟨a * γ₁ - b * γ₂, γ₁, -γ₂, by rw [mul_neg, sub_eq_add_neg], ⟨w, ?_⟩, ⟨z', ?_⟩⟩
  · rw [sub_mul, mul_assoc, mul_assoc, ← e1, ← e3, mul_sub, mul_one, mul_neg, ← mul_assoc,
      ← mul_assoc, hrel]; abel
  · have h : (a * γ₁ - b * γ₂) * -z' = -b := by
      rw [sub_mul, mul_assoc, mul_assoc, ← e2, ← e4, mul_sub, mul_one, mul_neg, ← mul_assoc,
        ← mul_assoc, hrel]; abel
    rw [mul_neg] at h
    exact (neg_inj.mp h).symm

/-- Every sum `g₁ D + g₂ D` is principal. -/
theorem exists_gen_pair (hore : RightOre D) (g₁ g₂ : D) :
    ∃ k : D, ∀ r, k ∣ r ↔ ∃ α β, r = g₁ * α + g₂ * β := by
  obtain ⟨d, u, v, hd, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := exists_gcd hore g₁ g₂
  refine ⟨d, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩; exact ⟨u * s, v * s, by rw [hd]; noncomm_ring⟩
  · rintro ⟨α, β, rfl⟩; exact ⟨a' * α + b' * β, by rw [ha', hb']; noncomm_ring⟩

/-- **Right lcm**: `aD ∩ bD` is principal. -/
theorem exists_lcm (hore : RightOre D) (a b : D) :
    ∃ m : D, ∀ x, m ∣ x ↔ a ∣ x ∧ b ∣ x := by
  obtain ⟨d, u, v, hd, ⟨a', rfl⟩, ⟨b', rfl⟩⟩ := exists_gcd hore a b
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, fun x => by simp [zero_dvd_iff]⟩
  have huv : a' * u + b' * v = 1 :=
    eq_one_of_mul_right hd0 (by rw [mul_add, ← mul_assoc, ← mul_assoc, ← hd])
  obtain ⟨e, he⟩ := exists_gen_pair hore (a' * (1 - u * a')) (a' * u * b')
  obtain ⟨α, β, heab⟩ := (he e).mp dvd_rfl
  have hb'e : e = b' * (v * a' * α + (1 - v * b') * β) := by
    have h : a' * (1 - u * a') * α + a' * u * b' * β - b' * (v * a' * α + (1 - v * b') * β) =
        (1 - (a' * u + b' * v)) * (a' * α - b' * β) := by noncomm_ring
    rw [huv, sub_self, zero_mul] at h
    rw [heab]; exact sub_eq_zero.mp h
  refine ⟨d * e, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨((1 - u * a') * α + u * b' * β) * k, ?_⟩, ⟨(v * a' * α + (1 - v * b') * β) * k, ?_⟩⟩
    · rw [heab]; noncomm_ring
    · rw [hb'e]; noncomm_ring
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have h12 : a' * k₁ = b' * k₂ := mul_left_cancel₀ hd0 (by rw [← mul_assoc, ← mul_assoc, ← hk₁, ← hk₂])
    obtain ⟨t, ht⟩ := (he (a' * k₁)).mpr ⟨k₁, k₂, by
      have h : a' * (1 - u * a') * k₁ + a' * u * b' * k₂ = a' * k₁ - a' * u * (a' * k₁ - b' * k₂) := by
        noncomm_ring
      rw [h, h12, sub_self, mul_zero, sub_zero]⟩
    exact ⟨t, by rw [hk₁, mul_assoc, ht, mul_assoc]⟩

/-- Restricted DCC (left Noetherian): among left factors of `a ≠ 0` there is a minimal principal
right ideal. -/
theorem exists_min_dvd {a : D} (ha : a ≠ 0) (S : Set D) (hS : ∀ c ∈ S, c ∣ a)
    (hne : S.Nonempty) : ∃ c ∈ S, ∀ c' ∈ S, c ∣ c' → c' ∣ c := by
  let A : Set (Ideal D) := {L | ∃ c ∈ S, ∃ d, a = c * d ∧ L = Ideal.span {d}}
  have hA : A.Nonempty := by
    obtain ⟨c, hc⟩ := hne; obtain ⟨d, hd⟩ := hS c hc; exact ⟨_, c, hc, d, hd, rfl⟩
  obtain ⟨L₀, ⟨c₀, hc₀, d₀, had₀, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian D D) A hA
  refine ⟨c₀, hc₀, fun c' hc' ⟨e, he⟩ => ?_⟩
  obtain ⟨d', hd'⟩ := hS c' hc'
  have hc0 : c₀ ≠ 0 := by rintro rfl; rw [zero_mul] at had₀; exact ha had₀
  have hd'0 : d' ≠ 0 := by rintro rfl; rw [mul_zero] at hd'; exact ha hd'
  have hde : d₀ = e * d' := mul_left_cancel₀ hc0 (by rw [← had₀, ← mul_assoc, ← he, hd'])
  have hle : Ideal.span {d₀} ≤ Ideal.span {d'} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨e, hde.symm⟩)
  have heq := eq_of_le_of_not_lt hle (hmax _ ⟨c', hc', d', hd', rfl⟩)
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self d')
  have hfe : f * e = 1 := eq_one_of_mul_left hd'0 (by rw [mul_assoc, ← hde, hf])
  exact ⟨f, by rw [he, mul_assoc, mul_eq_one_comm' hfe, mul_one]⟩

/-- `a` is *finite*: `D ⧸ D a` has finite length (it is always Noetherian). -/
def IsFin (a : D) : Prop := IsArtinian D (D ⧸ Ideal.span {a})

omit [IsPrincipalIdealRing D] in
/-- Over a finite `a ≠ 0`, ACC on principal right ideals containing `a`. -/
theorem exists_max_dvd_of_isFin {a : D} (ha : a ≠ 0) (hf : IsFin a) (S : Set D)
    (hS : ∀ c ∈ S, c ∣ a) (hne : S.Nonempty) : ∃ c ∈ S, ∀ c' ∈ S, c' ∣ c → c ∣ c' := by
  have : IsArtinian D (D ⧸ Ideal.span {a}) := hf
  let A : Set (Submodule D (D ⧸ Ideal.span {a})) :=
    {N | ∃ c ∈ S, ∃ d, a = c * d ∧ N = Submodule.map (Ideal.span {a}).mkQ (Ideal.span {d})}
  have hA : A.Nonempty := by
    obtain ⟨c, hc⟩ := hne; obtain ⟨d, hd⟩ := hS c hc; exact ⟨_, c, hc, d, hd, rfl⟩
  obtain ⟨N₀, ⟨c₀, hc₀, d₀, had₀, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal A hA
  refine ⟨c₀, hc₀, fun c' hc' ⟨e, he⟩ => ?_⟩
  have hc'0 : c' ≠ 0 := by rintro rfl; rw [zero_mul] at he; subst he; rw [zero_mul] at had₀; exact ha had₀
  have hd0 : d₀ ≠ 0 := by rintro rfl; rw [mul_zero] at had₀; exact ha had₀
  have had' : a = c' * (e * d₀) := by rw [had₀, he, mul_assoc]
  have hle : Ideal.span {e * d₀} ≤ Ideal.span {d₀} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hmle := Submodule.map_mono (f := (Ideal.span {a}).mkQ) hle
  have heq := eq_of_le_of_not_lt hmle (hmin _ ⟨c', hc', e * d₀, had', rfl⟩)
  have hc := congrArg (Submodule.comap (Ideal.span {a}).mkQ) heq
  simp only [Submodule.comap_map_mkQ] at hc
  have ha1 : Ideal.span {a} ≤ Ideal.span {e * d₀} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨c', had'.symm⟩)
  have ha0 : Ideal.span {a} ≤ Ideal.span {d₀} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨c₀, had₀.symm⟩)
  rw [sup_eq_right.mpr ha1, sup_eq_right.mpr ha0] at hc
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (hc ▸ Ideal.mem_span_singleton_self d₀)
  have hfe : f * e = 1 := eq_one_of_mul_left hd0 (by rw [mul_assoc, hf])
  exact ⟨f, by rw [he, mul_assoc, mul_eq_one_comm' hfe, mul_one]⟩

/-- Conversely, ACC on principal right ideals containing `a` makes `a` finite. -/
theorem isFin_of_acc {a : D} (ha : a ≠ 0)
    (h : ∀ S : Set D, S.Nonempty → (∀ c ∈ S, c ∣ a) → ∃ c ∈ S, ∀ c' ∈ S, c' ∣ c → c ∣ c') :
    IsFin a := by
  unfold IsFin
  refine set_has_minimal_iff_artinian.mp fun A hA => ?_
  set q := (Ideal.span {a}).mkQ with hq
  have hgen : ∀ N : Submodule D (D ⧸ Ideal.span {a}),
      ∃ c d, a = c * d ∧ N.comap q = Ideal.span {d} := by
    intro N
    obtain ⟨d, hd⟩ := exists_gen (N.comap q)
    have hm : a ∈ N.comap q := by
      rw [Submodule.mem_comap, hq, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self a)]
      exact N.zero_mem
    rw [hd] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    exact ⟨c, d, hc.symm, hd⟩
  let S : Set D := {c | ∃ N ∈ A, ∃ d, a = c * d ∧ N.comap q = Ideal.span {d}}
  obtain ⟨N₁, hN₁⟩ := hA
  obtain ⟨c₁, d₁, h1, h1'⟩ := hgen N₁
  obtain ⟨c₀, ⟨N₀, hN₀, d₀, had₀, hN₀d⟩, hmax⟩ :=
    h S ⟨c₁, N₁, hN₁, d₁, h1, h1'⟩ (fun c ⟨N, _, d, hd, _⟩ => ⟨d, hd⟩)
  refine ⟨N₀, hN₀, fun N hN hlt => ?_⟩
  obtain ⟨c, d, had, hNd⟩ := hgen N
  have hle : N.comap q ≤ N₀.comap q := Submodule.comap_mono hlt.le
  rw [hNd, hN₀d] at hle
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self d))
  have hd0 : d₀ ≠ 0 := by rintro rfl; rw [mul_zero] at had₀; exact ha had₀
  have hc₀0 : c₀ ≠ 0 := by rintro rfl; rw [zero_mul] at had₀; exact ha had₀
  have hc0 : c₀ = c * e := mul_right_cancel₀ hd0 (by rw [← had₀, mul_assoc, he, ← had])
  obtain ⟨f, hf⟩ := hmax c ⟨N, hN, d, had, hNd⟩ ⟨e, hc0⟩
  have hfe : f * e = 1 := eq_one_of_mul_right hc₀0 (by rw [← mul_assoc, ← hf, ← hc0])
  have hle' : N₀.comap q ≤ N.comap q := by
    rw [hNd, hN₀d, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨f, by rw [← he, ← mul_assoc, hfe, one_mul]⟩
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective _
  rw [← Submodule.map_comap_eq_of_surjective hsurj N₀,
    ← Submodule.map_comap_eq_of_surjective hsurj N] at hlt
  exact hlt.not_ge (Submodule.map_mono hle')

omit [IsDomain D] [IsPrincipalIdealRing D] in
theorem isFin_one : IsFin (1 : D) := by
  unfold IsFin
  rw [Ideal.span_singleton_one]
  infer_instance

omit [IsDomain D] [IsPrincipalIdealRing D] in
/-- Finiteness is multiplicative (`D/Dx → D/Dxy → D/Dy → 0` is exact). -/
theorem isFin_mul {x y : D} (hx : IsFin x) (hy : IsFin y) : IsFin (x * y) := by
  have : IsArtinian D (D ⧸ Ideal.span {x}) := hx
  have : IsArtinian D (D ⧸ Ideal.span {y}) := hy
  have h1 : Ideal.span {x} ≤ Submodule.comap (LinearMap.toSpanSingleton D D y) (Ideal.span {x * y}) := by
    intro r hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have h2 : Ideal.span {x * y} ≤ Ideal.span {y} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  unfold IsFin
  refine isArtinian_of_range_eq_ker (Submodule.mapQ _ _ _ h1) (Submodule.factor h2) ?_
  ext z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · rintro ⟨r', hr'⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r'
    rw [Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, Submodule.Quotient.eq] at hr'
    rw [LinearMap.mem_ker, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hw : w = r • y - (r • y - w) := by abel
    rw [hw]
    refine sub_mem ?_ (h2 hr')
    rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro hw
    rw [LinearMap.mem_ker, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hw
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨Submodule.Quotient.mk r, by
      rw [Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩

/-- **Beauregard, Prop. 1 (mirrored)**: a right ideal containing a nonzero finite element is
principal. -/
theorem exists_gen_right_of_isFin (hore : RightOre D) (I : Set D)
    (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hmul : ∀ x ∈ I, ∀ r, x * r ∈ I)
    {a : D} (ha : a ≠ 0) (haI : a ∈ I) (hf : IsFin a) : ∃ c, ∀ r, r ∈ I ↔ c ∣ r := by
  obtain ⟨c, ⟨hca, hcI⟩, hmax⟩ := exists_max_dvd_of_isFin ha hf {c | c ∣ a ∧ c ∈ I}
    (fun c h => h.1) ⟨a, dvd_rfl, haI⟩
  refine ⟨c, fun r => ⟨fun hr => ?_, fun ⟨s, hs⟩ => hs ▸ hmul c hcI s⟩⟩
  obtain ⟨d, u, v, hd, hdc, hdr⟩ := exists_gcd hore c r
  have hdI : d ∈ I := hd ▸ hadd _ (hmul c hcI u) _ (hmul r hr v)
  exact (hmax d ⟨hdc.trans hca, hdI⟩ hdc).trans hdr

/-- For an atom `p` (`D p` a maximal left ideal), `p D` is a maximal right ideal. -/
theorem exists_comax_of_not_dvd (hore : RightOre D) {p : D} (hp0 : p ≠ 0)
    (hp : (Ideal.span {p}).IsMaximal) {x : D} (hx : ¬ p ∣ x) :
    ∃ u v, x * u + p * v = 1 := by
  obtain ⟨d, u, v, hd, hdx, ⟨e, he⟩⟩ := exists_gcd hore x p
  have hle : Ideal.span {p} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨d, he.symm⟩)
  by_cases htop : Ideal.span {e} = ⊤
  · exfalso
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : D) ∈ _)
    have hef := mul_eq_one_comm' hf
    exact hx (dvd_trans ⟨f, by rw [he, mul_assoc, hef, mul_one]⟩ hdx)
  · have heq := hp.eq_of_le htop hle
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e)
    have hdg : d * g = 1 := eq_one_of_mul_left hp0 (by rw [mul_assoc, hg, ← he])
    exact ⟨u * g, v * g, by rw [← mul_assoc, ← mul_assoc, ← add_mul, ← hd, hdg]⟩

/-- `{r | p ∣ x r}` is a principal right ideal. -/
theorem exists_K (hore : RightOre D) {p : D} (hp0 : p ≠ 0) (hp : (Ideal.span {p}).IsMaximal)
    (x : D) : ∃ k, ∀ r, k ∣ r ↔ p ∣ x * r := by
  by_cases hx : p ∣ x
  · exact ⟨1, fun r => ⟨fun _ => hx.mul_right r, fun _ => one_dvd r⟩⟩
  obtain ⟨u, v, huv⟩ := exists_comax_of_not_dvd hore hp0 hp hx
  obtain ⟨k, hk⟩ := exists_gen_pair hore (u * p) (1 - u * x)
  refine ⟨k, fun r => (hk r).trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, β, rfl⟩
    have h1 : x * u = 1 - p * v := eq_sub_of_add_eq huv
    refine ⟨α - v * p * α + v * x * β, ?_⟩
    calc x * (u * p * α + (1 - u * x) * β) = (x * u) * p * α + (1 - x * u) * x * β := by
          noncomm_ring
      _ = _ := by rw [h1]; noncomm_ring
  · rintro ⟨s, hs⟩
    exact ⟨s, r, by
      calc r = u * (x * r) + (1 - u * x) * r := by noncomm_ring
        _ = _ := by rw [hs, ← mul_assoc]⟩

/-- Finite intersections of the right ideals `{r | p ∣ x r}` are principal. -/
theorem exists_K_finset (hore : RightOre D) {p : D} (hp0 : p ≠ 0)
    (hp : (Ideal.span {p}).IsMaximal) (F : Finset D) :
    ∃ k, ∀ r, k ∣ r ↔ ∀ x ∈ F, p ∣ x * r := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, fun r => by simp⟩
  | insert x F _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨kx, hkx⟩ := exists_K hore hp0 hp x
    obtain ⟨m, hm⟩ := exists_lcm hore kx k
    exact ⟨m, fun r => by rw [hm, hkx, hk, Finset.forall_mem_insert]⟩

omit [IsDomain D] [IsPrincipalIdealRing D] in
theorem mem_span_op {c : D} {r : Dᵐᵒᵖ} :
    r ∈ Ideal.span {MulOpposite.op c} ↔ c ∣ r.unop := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s.unop, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨MulOpposite.op k, MulOpposite.unop_injective (by simp [hk])⟩

/-- If `a D` is a finite intersection of right ideals `{r | p ∣ x r}` (each `D` or maximal), then
the right module `D / a D` has finite length, so ACC holds on principal right ideals above `a`. -/
theorem acc_of_finset (hore : RightOre D) {p : D} (hp0 : p ≠ 0)
    (hp : (Ideal.span {p}).IsMaximal) (F : Finset D) {a : D}
    (ha : ∀ r, a ∣ r ↔ ∀ x ∈ F, p ∣ x * r) :
    ∀ S : Set D, S.Nonempty → (∀ c ∈ S, c ∣ a) → ∃ c ∈ S, ∀ c' ∈ S, c' ∣ c → c ∣ c' := by
  let K : D → Ideal Dᵐᵒᵖ := fun x =>
    { carrier := {r | p ∣ x * r.unop}
      add_mem' := fun {r s} hr hs => by
        simp only [Set.mem_ofPred_eq, MulOpposite.unop_add, mul_add] at *; exact dvd_add hr hs
      zero_mem' := by simp
      smul_mem' := fun c r hr => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, MulOpposite.unop_mul] at *
        rw [← mul_assoc]; exact hr.mul_right _ }
  have hK : ∀ x r, r ∈ K x ↔ p ∣ x * r.unop := fun _ _ => Iff.rfl
  have hnoeth : ∀ x, IsNoetherian Dᵐᵒᵖ (Dᵐᵒᵖ ⧸ K x) := by
    intro x
    by_cases hx : p ∣ x
    · have htop : K x = ⊤ := eq_top_iff.mpr fun r _ => (hK x r).mpr (hx.mul_right _)
      rw [htop]; infer_instance
    · have hmax : (K x).IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨fun h => hx (by simpa using (hK x 1).mp h), fun J r hKJ hr hrJ => ?_⟩
        obtain ⟨u, v, huv⟩ := exists_comax_of_not_dvd hore hp0 hp (x := x * r.unop) ((hK x r).not.mp hr)
        have h1 : (1 : Dᵐᵒᵖ) = MulOpposite.op (u * x) * r + MulOpposite.op (1 - r.unop * u * x) := by
          apply MulOpposite.unop_injective
          simp only [MulOpposite.unop_one, MulOpposite.unop_add, MulOpposite.unop_mul,
            MulOpposite.unop_op]
          noncomm_ring
        rw [h1]
        refine J.add_mem (J.mul_mem_left _ hrJ) (hKJ ((hK x _).mpr ?_))
        refine ⟨v * x, ?_⟩
        rw [MulOpposite.unop_op]
        calc x * (1 - r.unop * u * x) = x - (x * r.unop * u) * x := by noncomm_ring
          _ = p * (v * x) := by rw [eq_sub_of_add_eq huv]; noncomm_ring
      have : IsSimpleModule Dᵐᵒᵖ (Dᵐᵒᵖ ⧸ K x) := (isSimpleModule_iff_isCoatom).mpr hmax.out
      infer_instance
  let φ : Dᵐᵒᵖ →ₗ[Dᵐᵒᵖ] ((x : F) → Dᵐᵒᵖ ⧸ K x) := LinearMap.pi fun x => (K x).mkQ
  have hker : ∀ r, r ∈ LinearMap.ker φ ↔ a ∣ r.unop := by
    intro r
    rw [ha, LinearMap.mem_ker]
    constructor
    · intro h x hx
      have := congrFun h ⟨x, hx⟩
      exact (hK x r).mp (by simpa [φ, Submodule.Quotient.mk_eq_zero] using this)
    · intro h; funext x
      simpa [φ, Submodule.Quotient.mk_eq_zero] using (hK x.val r).mpr (h x.val x.property)
  have : IsNoetherian Dᵐᵒᵖ (Dᵐᵒᵖ ⧸ LinearMap.ker φ) :=
    isNoetherian_of_linearEquiv (LinearMap.quotKerEquivRange φ).symm
  intro S hne hS
  let q := (LinearMap.ker φ).mkQ
  let A : Set (Submodule Dᵐᵒᵖ (Dᵐᵒᵖ ⧸ LinearMap.ker φ)) :=
    {N | ∃ c ∈ S, N = Submodule.map q (Ideal.span {MulOpposite.op c})}
  obtain ⟨N₀, ⟨c₀, hc₀, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr this A (by obtain ⟨c, hc⟩ := hne; exact ⟨_, c, hc, rfl⟩)
  refine ⟨c₀, hc₀, fun c' hc' ⟨e, he⟩ => ?_⟩
  have hle : Ideal.span {MulOpposite.op c₀} ≤ Ideal.span {MulOpposite.op c'} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (mem_span_op.mpr ⟨e, by simpa using he⟩)
  have heq := eq_of_le_of_not_lt (Submodule.map_mono (f := q) hle) (hmax _ ⟨c', hc', rfl⟩)
  have hc := congrArg (Submodule.comap q) heq
  simp only [q, Submodule.comap_map_mkQ] at hc
  have hkle : ∀ c ∈ S, LinearMap.ker φ ≤ Ideal.span {MulOpposite.op c} := fun c hc r hr =>
    mem_span_op.mpr ((hS c hc).trans ((hker r).mp hr))
  rw [sup_eq_right.mpr (hkle c₀ hc₀), sup_eq_right.mpr (hkle c' hc')] at hc
  have := mem_span_op.mp (hc ▸ Ideal.mem_span_singleton_self (MulOpposite.op c'))
  simpa using this

/-- **Bound of an atom** (Cohn, FIR Thm 6.2.1 + Beauregard, mirrored): if the largest two-sided
ideal `{r | ∀ x, p ∣ x r}` inside `p D` is nonzero, it is `a D` with `a` finite. -/
theorem exists_rightAnn (hore : RightOre D) {p : D} (hp0 : p ≠ 0)
    (hp : (Ideal.span {p}).IsMaximal) {t₀ : D} (ht₀ : t₀ ≠ 0) (ht : ∀ x, p ∣ x * t₀) :
    ∃ a, a ≠ 0 ∧ IsFin a ∧ ∀ r, a ∣ r ↔ ∀ x, p ∣ x * r := by
  let S : Set D := {k | k ∣ t₀ ∧ ∃ F : Finset D, ∀ r, k ∣ r ↔ ∀ x ∈ F, p ∣ x * r}
  obtain ⟨k, ⟨hkt, F, hkF⟩, hmin⟩ := exists_min_dvd ht₀ S (fun k h => h.1)
    ⟨1, one_dvd _, ∅, fun r => by simp⟩
  have hk : ∀ r, k ∣ r ↔ ∀ x, p ∣ x * r := by
    intro r
    refine ⟨fun hr x => ?_, fun h => (hkF r).mpr fun x _ => h x⟩
    classical
    obtain ⟨k', hk'⟩ := exists_K_finset hore hp0 hp (insert x F)
    have hk'S : k' ∈ S := ⟨(hk' t₀).mpr fun y _ => ht y, insert x F, hk'⟩
    have hkk' : k ∣ k' := (hkF k').mpr fun y hy =>
      (hk' k').mp dvd_rfl y (Finset.mem_insert_of_mem hy)
    exact (hk' r).mp ((hmin k' hk'S hkk').trans hr) x (Finset.mem_insert_self x F)
  have hk0 : k ≠ 0 := by rintro rfl; exact ht₀ (zero_dvd_iff.mp hkt)
  exact ⟨k, hk0, isFin_of_acc hk0 (acc_of_finset hore hp0 hp F hkF), hk⟩

/-- `a` is *invariant*: `D a = a D`. -/
def IsInv (a : D) : Prop := (∀ r, ∃ s, r * a = a * s) ∧ (∀ r, ∃ s, a * r = s * a)

omit [IsDomain D] [IsPrincipalIdealRing D] in
theorem isInv_one : IsInv (1 : D) :=
  ⟨fun r => ⟨r, by simp⟩, fun r => ⟨r, by simp⟩⟩

omit [IsDomain D] [IsPrincipalIdealRing D] in
theorem isInv_mul {a b : D} (ha : IsInv a) (hb : IsInv b) : IsInv (a * b) := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · obtain ⟨s, hs⟩ := ha.1 r; obtain ⟨s', hs'⟩ := hb.1 s
    exact ⟨s', by rw [← mul_assoc, hs, mul_assoc, hs', mul_assoc]⟩
  · obtain ⟨s, hs⟩ := hb.2 r; obtain ⟨s', hs'⟩ := ha.2 s
    exact ⟨s', by rw [mul_assoc, hs, ← mul_assoc, hs', mul_assoc]⟩

/-- In a left PID domain, if `a D` is two-sided then `a D = D a`. -/
theorem isInv_of_dvd_mul {a : D} (ha : a ≠ 0) (h : ∀ r, a ∣ r * a) : IsInv a := by
  refine ⟨fun r => (h r).imp fun s hs => hs, fun r => ?_⟩
  let J : Ideal D :=
    { carrier := {x | a ∣ x}
      add_mem' := fun hx hy => dvd_add hx hy
      zero_mem' := dvd_zero a
      smul_mem' := fun c x hx => by
        obtain ⟨k, rfl⟩ := hx
        obtain ⟨s, hs⟩ := h c
        exact ⟨s * k, by rw [smul_eq_mul, ← mul_assoc, hs, mul_assoc]⟩ }
  obtain ⟨b, hb⟩ := exists_gen J
  have haJ : a ∈ J := dvd_rfl
  have hbJ : b ∈ J := hb ▸ Ideal.mem_span_singleton_self b
  obtain ⟨w, hw⟩ := hbJ
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [hb, Ideal.span_singleton_eq_bot.mpr rfl] at haJ; exact ha haJ
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact hb0 hw
  have hm : a * (r * w) ∈ J := ⟨r * w, rfl⟩
  rw [hb] at hm
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
  exact ⟨s, mul_right_cancel₀ hw0 (by rw [mul_assoc, mul_assoc, ← hs, hw])⟩

/-- **Beauregard Thm 12 (mirrored), weak form**: every nonzero two-sided ideal of a right Ore
left PID domain contains a nonzero finite invariant element. -/
theorem exists_fin_inv (hore : RightOre D) :
    ∀ T : Ideal D, T.IsTwoSided → T ≠ ⊥ → ∃ t ∈ T, t ≠ 0 ∧ IsFin t ∧ IsInv t := by
  intro T
  induction T using WellFoundedGT.induction with
  | _ T IH =>
  intro hTs hT
  by_cases htop : T = ⊤
  · exact ⟨1, htop ▸ Submodule.mem_top, one_ne_zero, isFin_one, isInv_one⟩
  obtain ⟨M, hM, hTM⟩ := Ideal.exists_le_maximal T htop
  obtain ⟨p, rfl⟩ := exists_gen M
  have hp0 : p ≠ 0 := by
    rintro rfl; exact hT (le_bot_iff.mp (by simpa using hTM))
  have hpM : ∀ y, y ∈ Ideal.span {p} → y ∣ 1 → False := fun y hy hy1 =>
    hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      obtain ⟨k, hk⟩ := hy1
      have : k * y = 1 := mul_eq_one_comm' hk.symm
      rw [← this]; exact Ideal.mul_mem_left _ _ hy))
  -- `T ⊆ p D`: Dedekind-finiteness of the left Noetherian `D / T`
  have hC : ∀ t ∈ T, ∀ x, p ∣ x * t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, htT, x, hx⟩ := hcon
    have hcT : x * t ∈ T := T.mul_mem_left x htT
    obtain ⟨u, v, huv⟩ := exists_comax_of_not_dvd hore hp0 hM hx
    have hv : T ≤ Submodule.comap (LinearMap.toSpanSingleton D D v) T := fun y hy => by
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hTs.mul_mem_of_left v hy
    let ρ := Submodule.mapQ T T (LinearMap.toSpanSingleton D D v) hv
    have hρ : ∀ y, ρ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (y * v) := fun _ => rfl
    have hsurj : Function.Surjective ρ := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine ⟨Submodule.Quotient.mk (y * p), ?_⟩
      rw [hρ, Submodule.Quotient.eq]
      have : y * p * v - y = -(y * (x * t) * u) := by
        calc y * p * v - y = y * (p * v) - y := by noncomm_ring
          _ = _ := by rw [eq_sub_of_add_eq' huv]; noncomm_ring
      rw [this]
      exact T.neg_mem (hTs.mul_mem_of_left u (T.mul_mem_left y hcT))
    have hinj := IsNoetherian.injective_of_surjective_endomorphism ρ hsurj
    have h0 : ρ (Submodule.Quotient.mk (v * p - 1)) = 0 := by
      rw [hρ, Submodule.Quotient.mk_eq_zero]
      have : (v * p - 1) * v = -(v * (x * t) * u) := by
        calc (v * p - 1) * v = v * (p * v) - v := by noncomm_ring
          _ = _ := by rw [eq_sub_of_add_eq' huv]; noncomm_ring
      rw [this]
      exact T.neg_mem (hTs.mul_mem_of_left u (T.mul_mem_left v hcT))
    rw [← map_zero ρ] at h0
    have h1 := (Submodule.Quotient.mk_eq_zero _).mp (hinj h0)
    have h2 : (1 : D) ∈ Ideal.span {p} := by
      have := hTM h1
      have hvp : v * p ∈ Ideal.span {p} := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      simpa using (Ideal.span {p}).sub_mem hvp this
    exact hpM 1 h2 dvd_rfl
  obtain ⟨t₀, ht₀T, ht₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  obtain ⟨a, ha0, haF, hA⟩ := exists_rightAnn hore hp0 hM ht₀ (hC t₀ ht₀T)
  have haI : IsInv a := isInv_of_dvd_mul ha0 fun r => (hA _).mpr fun x => by
    rw [← mul_assoc]; exact (hA a).mp dvd_rfl (x * r)
  have hTa : ∀ t ∈ T, a ∣ t := fun t ht => (hA t).mpr (hC t ht)
  have haM : a ∈ Ideal.span {p} := by
    obtain ⟨z, hz⟩ := (hA a).mp dvd_rfl 1
    rw [one_mul] at hz
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact ha0 hz
    obtain ⟨s, hs⟩ := haI.2 z
    have : a = s * p := mul_right_cancel₀ hz0 (by rw [hs, mul_assoc, ← hz])
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let T' : Ideal D :=
    { carrier := {y | a * y ∈ T}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, mul_add] at *; exact T.add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        obtain ⟨s, hs⟩ := haI.2 c
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
        rw [← mul_assoc, hs, mul_assoc]; exact T.mul_mem_left s hy }
  have hT's : T'.IsTwoSided := ⟨fun {y} r hy => by
    change a * (y * r) ∈ T; rw [← mul_assoc]; exact hTs.mul_mem_of_left r hy⟩
  have hle : T ≤ T' := fun y hy => T.mul_mem_left a hy
  have hlt : T < T' := by
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨g, hg⟩ := exists_gen T
    have hgT : g ∈ T := hg ▸ Ideal.mem_span_singleton_self g
    have hg0 : g ≠ 0 := by rintro rfl; exact hT (by rw [hg, Ideal.span_singleton_eq_bot.mpr rfl])
    obtain ⟨y, hy⟩ := hTa g hgT
    have hyT' : y ∈ T' := by change a * y ∈ T; rw [← hy]; exact hgT
    rw [← heq, hg] at hyT'
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyT'
    have has : a * s = 1 := eq_one_of_mul_left hg0 (by rw [mul_assoc, hs, ← hy])
    exact hpM a haM ⟨s, has.symm⟩
  obtain ⟨z, hzT', hz0, hzF, hzI⟩ := IH T' hlt hT's (ne_bot_of_le_ne_bot hT hle)
  exact ⟨a * z, hzT', mul_ne_zero ha0 hz0, isFin_mul haF hzF, isInv_mul haI hzI⟩

/-- Criterion: if every nonzero principal right ideal contains a nonzero finite element, `D` is a
principal right ideal ring. -/
theorem isPrincipalIdealRing_op_of_forall (hore : RightOre D)
    (h : ∀ x : D, x ≠ 0 → ∃ t, t ≠ 0 ∧ IsFin t ∧ x ∣ t) : IsPrincipalIdealRing Dᵐᵒᵖ := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hx0 : r.unop ≠ 0 := by simpa using hr0
  obtain ⟨t, ht0, htF, ⟨k, hk⟩⟩ := h r.unop hx0
  obtain ⟨c, hc⟩ := exists_gen_right_of_isFin hore {y : D | MulOpposite.op y ∈ I}
    (fun x hx y hy => by simpa using I.add_mem hx hy)
    (fun x hx r => by simpa using I.mul_mem_left (MulOpposite.op r) hx) ht0
    (by simpa [hk] using I.mul_mem_left (MulOpposite.op k) hrI) htF
  refine ⟨⟨MulOpposite.op c, ?_⟩⟩
  ext y
  exact (hc y.unop).trans mem_span_op.symm

/-- **Beauregard, Cor. 6 (mirrored)**: a right bounded right Ore left PID domain is a right PID. -/
theorem isPrincipalIdealRing_op_of_rightBounded (hore : RightOre D)
    (hb : ∀ x : D, x ≠ 0 → ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ ∀ t ∈ T, x ∣ t) :
    IsPrincipalIdealRing Dᵐᵒᵖ :=
  isPrincipalIdealRing_op_of_forall hore fun x hx => by
    obtain ⟨T, hTs, hT, hTx⟩ := hb x hx
    obtain ⟨t, htT, ht0, htF, -⟩ := exists_fin_inv hore T hTs hT
    exact ⟨t, ht0, htF, hTx t htT⟩

/-- **Beauregard, Cor. 13 (mirrored, other side)**: a left bounded right Ore left PID domain is a
right PID. -/
theorem isPrincipalIdealRing_op_of_leftBounded (hore : RightOre D)
    (hb : ∀ x : D, x ≠ 0 → ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ T ≤ Ideal.span {x}) :
    IsPrincipalIdealRing Dᵐᵒᵖ :=
  isPrincipalIdealRing_op_of_forall hore fun x hx => by
    obtain ⟨T, hTs, hT, hTx⟩ := hb x hx
    obtain ⟨t, htT, ht0, htF, htI⟩ := exists_fin_inv hore T hTs hT
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hTx htT)
    have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact ht0 hr.symm
    obtain ⟨s, hs⟩ := htI.1 r
    refine ⟨t, ht0, htF, s, ?_⟩
    rw [← hr] at hs ⊢
    exact mul_left_cancel₀ hr0 (by rw [hs, mul_assoc])

/-- If every atom `p` has `p D` two-sided, a right Ore left PID domain is right bounded. -/
theorem rightBounded_of_atom
    (hinv : ∀ p : D, p ≠ 0 → (Ideal.span {p}).IsMaximal → ∀ r, p ∣ r * p) :
    ∀ x : D, x ≠ 0 → ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ ∀ t ∈ T, x ∣ t := by
  suffices H : ∀ L : Ideal D, ∀ x : D, L = Ideal.span {x} → x ≠ 0 →
      ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ ∀ t ∈ T, x ∣ t from
    fun x hx => H _ x rfl hx
  intro L
  induction L using WellFoundedGT.induction with
  | _ L IH =>
  intro x hL hx
  by_cases htop : Ideal.span {x} = ⊤
  · obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : D) ∈ _)
    refine ⟨⊤, ⟨fun _ _ => Submodule.mem_top⟩, top_ne_bot, fun t _ => ⟨f * t, ?_⟩⟩
    rw [← mul_assoc, mul_eq_one_comm' hf, one_mul]
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal _ htop
  obtain ⟨p, rfl⟩ := exists_gen M
  have hp0 : p ≠ 0 := by
    rintro rfl; apply hx; simpa using hxM (Ideal.mem_span_singleton_self x)
  have hpI : IsInv p := isInv_of_dvd_mul hp0 (hinv p hp0 hM)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hxM (Ideal.mem_span_singleton_self x))
  obtain ⟨z, hz⟩ := hpI.1 y
  have hxz : x = p * z := by rw [← hy, hz]
  have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hxz; exact hx hxz
  have hlt : L < Ideal.span {z} := by
    rw [hL]
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨p, hxz.symm⟩)) fun heq => ?_
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self z)
    have hsp : s * p = 1 := eq_one_of_mul_left hz0 (by rw [mul_assoc, ← hxz, hs])
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hsp ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self p)))
  obtain ⟨T, hTs, hT, hTz⟩ := IH _ hlt z rfl hz0
  let T' : Ideal D :=
    { carrier := {w | ∃ t ∈ T, w = p * t}
      add_mem' := fun {a b} ⟨t, ht, ha⟩ ⟨t', ht', hb⟩ =>
        ⟨t + t', T.add_mem ht ht', by rw [ha, hb, mul_add]⟩
      zero_mem' := ⟨0, T.zero_mem, by simp⟩
      smul_mem' := fun c w ⟨t, ht, hw⟩ => by
        obtain ⟨s, hs⟩ := hpI.1 c
        exact ⟨s * t, T.mul_mem_left s ht, by rw [smul_eq_mul, hw, ← mul_assoc, hs, mul_assoc]⟩ }
  refine ⟨T', ⟨fun {w} r ⟨t, ht, hw⟩ => ⟨t * r, hTs.mul_mem_of_left r ht, by rw [hw, mul_assoc]⟩⟩,
    fun hbot => ?_, fun w ⟨t, ht, hw⟩ => ?_⟩
  · obtain ⟨t₀, ht₀, ht₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    have : p * t₀ ∈ T' := ⟨t₀, ht₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at this
    exact mul_ne_zero hp0 ht₀0 this
  · obtain ⟨k, hk⟩ := hTz t ht
    exact ⟨k, by rw [hw, hk, ← mul_assoc, hxz]⟩

end Domain

section Props

universe u

/-- Right Ore (DaRT `P_94.right`) in elementwise form, for a domain. -/
theorem rightOre_of_P_94_right {D : Type u} [Ring D] [IsDomain D] (h : P_94.right D) :
    RightOre D := by
  obtain ⟨inst⟩ := h
  intro a b ha hb
  have hb' : MulOpposite.op b ∈ nonZeroDivisors Dᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (by simpa using hb)
  have := inst.ore_eq (MulOpposite.op a) ⟨MulOpposite.op b, hb'⟩
  refine ⟨(inst.oreDenom (MulOpposite.op a) ⟨_, hb'⟩ : Dᵐᵒᵖ).unop,
    (inst.oreNum (MulOpposite.op a) ⟨_, hb'⟩).unop, ?_, ?_⟩
  · simp
  · have := congrArg MulOpposite.unop this
    simpa using this

/-- Right distributive domains are right Ore. -/
theorem rightOre_of_P_104_right {D : Type u} [Ring D] [IsDomain D] (h : P_104.right D) :
    RightOre D := by
  intro a b ha hb
  by_contra hcon
  push Not at hcon
  let I := Ideal.span {MulOpposite.op a}
  have hdist := h I (Ideal.span {MulOpposite.op (a + b)}) (Ideal.span {MulOpposite.op b})
  have hmem : MulOpposite.op a ∈ I ⊓ (Ideal.span {MulOpposite.op (a + b)} ⊔
      Ideal.span {MulOpposite.op b}) := by
    refine ⟨Ideal.mem_span_singleton_self _, ?_⟩
    have : MulOpposite.op a = MulOpposite.op (a + b) - MulOpposite.op b := by simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h1 : I ⊓ Ideal.span {MulOpposite.op b} = ⊥ := by
    rw [eq_bot_iff]; rintro r ⟨hr1, hr2⟩
    obtain ⟨x, hx⟩ := mem_span_op.mp hr1
    obtain ⟨y, hy⟩ := mem_span_op.mp hr2
    by_cases hx0 : x = 0
    · rw [Submodule.mem_bot]; apply MulOpposite.unop_injective; rw [hx, hx0, mul_zero]; rfl
    · exact absurd (hx.symm.trans hy) (hcon x y hx0)
  have h2 : I ⊓ Ideal.span {MulOpposite.op (a + b)} = ⊥ := by
    rw [eq_bot_iff]; rintro r ⟨hr1, hr2⟩
    obtain ⟨x, hx⟩ := mem_span_op.mp hr1
    obtain ⟨y, hy⟩ := mem_span_op.mp hr2
    have hby : a * (x - y) = b * y := by rw [mul_sub, ← hx, hy]; noncomm_ring
    by_cases hy0 : y = 0
    · rw [Submodule.mem_bot]; apply MulOpposite.unop_injective; rw [hy, hy0, mul_zero]; rfl
    · by_cases hxy : x - y = 0
      · exfalso; rw [hxy, mul_zero] at hby
        exact hy0 ((mul_eq_zero.mp hby.symm).resolve_left hb)
      · exact absurd hby (hcon _ _ hxy)
  rw [hdist, h1, h2, sup_bot_eq] at hmem
  exact ha (by simpa using hmem)

/-- The FPF test module `A ⧸ A a` (`a ≠ 0` in a domain) is never a generator, so it is not
faithful: some `t ≠ 0` has `t A ⊆ A a`. -/
theorem exists_ann_of_P_79 {A : Type u} [Ring A] [IsDomain A] (h : P_79.{u}.toPred A) {a : A}
    (ha : a ≠ 0) : ∃ t : A, t ≠ 0 ∧ ∀ y, t * y ∈ Ideal.span {a} := by
  by_cases hfaith : FaithfulSMul A (A ⧸ Ideal.span {a})
  · exfalso
    obtain ⟨n, f, hf⟩ := h (A ⧸ Ideal.span {a}) inferInstance hfaith
    have hk : ∀ k, f (Pi.single k (Submodule.Quotient.mk 1 : A ⧸ Ideal.span {a})) = 0 := fun k => by
      have h0 : a • (Pi.single k (Submodule.Quotient.mk 1 : A ⧸ Ideal.span {a}) :
          Fin n → A ⧸ Ideal.span {a}) = 0 := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self a), Pi.single_zero]
      have := congrArg f h0
      rw [map_smul, map_zero, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left ha
    have hzero : ∀ k (x : A ⧸ Ideal.span {a}), f (Pi.single k x) = 0 := fun k x => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have : (Pi.single k (Submodule.Quotient.mk w : A ⧸ Ideal.span {a}) :
          Fin n → A ⧸ Ideal.span {a}) =
          w • (Pi.single k (Submodule.Quotient.mk 1 : A ⧸ Ideal.span {a})) := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, hk, smul_zero]
    obtain ⟨v, hv⟩ := hf 1
    rw [← Finset.univ_sum_single v, map_sum] at hv
    simp only [hzero, Finset.sum_const_zero] at hv
    exact zero_ne_one hv
  · obtain ⟨m₁, m₂, hm, hne⟩ : ∃ m₁ m₂ : A, (∀ x : A ⧸ Ideal.span {a}, m₁ • x = m₂ • x) ∧
        m₁ ≠ m₂ := by
      by_contra hc
      push Not at hc
      exact hfaith ⟨fun {m₁ m₂} h => hc m₁ m₂ h⟩
    refine ⟨m₁ - m₂, sub_ne_zero.mpr hne, fun y => ?_⟩
    have := hm (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      smul_eq_mul, smul_eq_mul, ← sub_mul] at this
    exact this

/-- Left FPF domains are left bounded. -/
theorem leftBounded_of_P_79_left {D : Type u} [Ring D] [IsDomain D] (h : P_79.{u}.left D)
    (x : D) (hx : x ≠ 0) :
    ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ T ≤ Ideal.span {x} := by
  obtain ⟨t, ht0, ht⟩ := exists_ann_of_P_79 h hx
  let T : Ideal D :=
    { carrier := {z | ∀ y, z * y ∈ Ideal.span {x}}
      add_mem' := fun ha hb y => by rw [add_mul]; exact Ideal.add_mem _ (ha y) (hb y)
      zero_mem' := fun y => by simp
      smul_mem' := fun c z hz y => by
        rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ (hz y) }
  refine ⟨T, ⟨fun {z} r hz y => by rw [mul_assoc]; exact hz (r * y)⟩, fun hbot => ht0 ?_,
    fun z hz => by simpa using hz 1⟩
  have : t ∈ T := ht
  rw [hbot] at this; exact this

/-- Right FPF domains are right bounded. -/
theorem rightBounded_of_P_79_right {D : Type u} [Ring D] [IsDomain D] (h : P_79.{u}.right D)
    (x : D) (hx : x ≠ 0) :
    ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ ∀ t ∈ T, x ∣ t := by
  obtain ⟨t, ht0, ht⟩ := exists_ann_of_P_79 (A := Dᵐᵒᵖ) h (a := MulOpposite.op x) (by simpa using hx)
  let T : Ideal D :=
    { carrier := {z | ∀ y, x ∣ y * z}
      add_mem' := fun ha hb y => by rw [mul_add]; exact dvd_add (ha y) (hb y)
      zero_mem' := fun y => by simp
      smul_mem' := fun c z hz y => by rw [smul_eq_mul, ← mul_assoc]; exact hz (y * c) }
  refine ⟨T, ⟨fun {z} r hz y => by rw [← mul_assoc]; exact (hz y).mul_right r⟩,
    fun hbot => ht0 ?_, fun z hz => by simpa using hz 1⟩
  have : t.unop ∈ T := fun y => by
    simpa using mem_span_op.mp (ht (MulOpposite.op y))
  rw [hbot, Submodule.mem_bot] at this
  simpa using this

/-- In a domain whose maximal right ideals are two-sided, `p D` is two-sided for every atom. -/
theorem atom_dvd_of_P_96_right {D : Type u} [Ring D] [IsDomain D] [IsPrincipalIdealRing D]
    (hore : RightOre D) (h : P_96.right D) (p : D) (hp0 : p ≠ 0)
    (hp : (Ideal.span {p}).IsMaximal) (r : D) : p ∣ r * p := by
  have hmax : (Ideal.span {MulOpposite.op p}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ?_, fun J y hle hy hyJ => ?_⟩
    · obtain ⟨k, hk⟩ := mem_span_op.mp h1
      exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        have : k * p = 1 := mul_eq_one_comm' (by simpa using hk.symm)
        rw [← this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self p)))
    · obtain ⟨u, v, huv⟩ := exists_comax_of_not_dvd hore hp0 hp (x := y.unop)
        (fun hd => hy (mem_span_op.mpr hd))
      have h1 : (1 : Dᵐᵒᵖ) = MulOpposite.op u * y + MulOpposite.op v * MulOpposite.op p := by
        apply MulOpposite.unop_injective; simp [huv]
      rw [h1]
      exact J.add_mem (J.mul_mem_left _ hyJ) (J.mul_mem_left _ (hle (Ideal.mem_span_singleton_self _)))
  have := h _ hmax _ (Ideal.mem_span_singleton_self _) (MulOpposite.op r)
  simpa using mem_span_op.mp this

/-- A right bounded domain is right Ore. -/
theorem rightOre_of_rightBounded {D : Type*} [Ring D] [IsDomain D]
    (hb : ∀ x : D, x ≠ 0 → ∃ T : Ideal D, T.IsTwoSided ∧ T ≠ ⊥ ∧ ∀ t ∈ T, x ∣ t) :
    RightOre D := by
  intro a b ha hb0
  obtain ⟨T₁, hT₁s, hT₁, hT₁a⟩ := hb a ha
  obtain ⟨T₂, -, hT₂, hT₂b⟩ := hb b hb0
  obtain ⟨t₁, ht₁, ht₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT₁
  obtain ⟨t₂, ht₂, ht₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT₂
  obtain ⟨x, hx⟩ := hT₁a _ (hT₁s.mul_mem_of_left t₂ ht₁)
  obtain ⟨y, hy⟩ := hT₂b _ (T₂.mul_mem_left t₁ ht₂)
  refine ⟨x, y, ?_, hx.symm.trans hy⟩
  rintro rfl; rw [mul_zero] at hx; exact mul_ne_zero ht₁0 ht₂0 hx

end Props

end DartLean.BeauregardPRI
