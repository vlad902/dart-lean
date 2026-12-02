module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Divisibility.BezoutCoherent
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_110.Def

public import DartLean.Slop.Annihilators.PIRNilDomain
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # NI left principal ideal rings that are right CS

An NI left PIR that is right CS is right coherent, right Bezout and right
Ore.  By `PIRNIDecomposition.exists_decomposition` it is a finite product of left PIRs `T`, each
with a nilpotent completely prime ideal `N`; each factor has only the idempotents `0`, `1`, so
right CS makes it **right uniform** (`RightUniform`, `rightUniform_factor`).

* *`N = 0`* (`isBezout_op_of_domain`): a left PID domain `T` that is right uniform is right Bezout.
  For `a₁ s = a₂ t ≠ 0` put `b = (s, -t)`, `T b₁ + T b₂ = T d`, `bᵢ = xᵢ d`, `d = y₁ b₁ + y₂ b₂`,
  so `y x = 1` and `a₁ x₁ + a₂ x₂ = 0`.  The left ideal `{v | ∃ u, u x₁ + v x₂ = 0} = T k₂` gives
  `k` with `k x = 0`, and the rows `y`, `k` span `T²`; writing `(a₁, a₂)` in that basis gives
  `aᵢ = c kᵢ` with `c ∈ a₁ T + a₂ T` (Cohn's 2-fir trick).  Coherence and the Ore condition follow
  (Bezout domain).
* *`N ≠ 0`* (`isUnit_of_notMem`): every `a ∉ N` is a unit.  With `W = Nᵐ = T w` the top power and
  `K = l.ann(W)`: `l.ann(w) = K`, an element `r` with `r w ≠ 0` has `w ∈ r W`, and `K ⊆ N`
  (if `a ∈ K ∖ N`, then `{y ∈ N | y N = 0} = W` gives `aᵏ Nᵐ⁺¹⁻ᵏ = 0` inductively, so `aᵐ N = 0`,
  against right uniformity).  Hence `1 - r t ∈ K ⊆ N` for `r ∉ N` and suitable `t`.
* *`N ≠ 0`, local* (`isPrincipalIdealRing_op`): with `N = T a₀`, right uniformity at the top layer
  and `a₀ s ∈ T a₀` give `Nᵏ = a₀ᵏ T` for all `k`, so the right ideals are the `Nᵏ`: `T` is a right
  PIR whose regular elements are units.
-/

universe u

namespace DartLean.PIRUniform

/-- **Right uniform**, elementwise: any two nonzero principal right ideals meet nontrivially. -/
def RightUniform (T : Type*) [Ring T] : Prop :=
  ∀ x y : T, x ≠ 0 → y ≠ 0 → ∃ s t : T, x * s = y * t ∧ x * s ≠ 0

/-! ### Right uniform factors of a right CS product -/

/-- A factor with only the trivial idempotents of a right CS finite product is right uniform. -/
theorem rightUniform_factor {ι : Type*} (T : ι → Type*) [∀ i, Ring (T i)]
    (hcs : P_110.right (∀ i, T i)) (i : ι)
    (hidem : ∀ e : T i, IsIdempotentElem e → e = 0 ∨ e = 1) : RightUniform (T i) := by
  classical
  intro x y hx hy
  set X : ∀ i, T i := Pi.single i x with hXdef
  set Y : ∀ i, T i := Pi.single i y with hYdef
  have hX0 : MulOpposite.op X ≠ 0 := by
    intro h
    apply hx
    have := congrFun (congrArg MulOpposite.unop h) i
    simpa [hXdef] using this
  have hY0 : MulOpposite.op Y ≠ 0 := by
    intro h
    apply hy
    have := congrFun (congrArg MulOpposite.unop h) i
    simpa [hYdef] using this
  obtain ⟨D, ⟨D', hDD'⟩, hID, hess⟩ := hcs (Ideal.span {MulOpposite.op X})
    (by rwa [Ne, Ideal.span_singleton_eq_bot])
  obtain ⟨d, hd, d', hd', h1⟩ : ∃ d ∈ D, ∃ d' ∈ D', d + d' = 1 := by
    have : (1 : (∀ i, T i)ᵐᵒᵖ) ∈ D ⊔ D' := by rw [hDD'.sup_eq_top]; trivial
    exact Submodule.mem_sup.mp this
  have hfix : ∀ z ∈ D, z * d = z := by
    intro z hz
    have h2 : z * d + z * d' = z := by rw [← mul_add, h1, mul_one]
    have hzd'D : z * d' ∈ D := by
      rw [eq_sub_of_add_eq' h2]
      exact D.sub_mem hz (D.mul_mem_left z hd)
    have hzd' : z * d' = 0 := by
      have hmem : z * d' ∈ D ⊓ D' := Submodule.mem_inf.mpr ⟨hzd'D, D'.mul_mem_left z hd'⟩
      rw [hDD'.inf_eq_bot] at hmem
      exact hmem
    rw [hzd', add_zero] at h2
    exact h2
  have hXD : MulOpposite.op X ∈ D := hID (Ideal.mem_span_singleton_self _)
  have hXd : d.unop * X = X := by
    have := congrArg MulOpposite.unop (hfix _ hXD)
    simpa using this
  have hdd : d.unop * d.unop = d.unop := by
    have := congrArg MulOpposite.unop (hfix _ hd)
    simpa using this
  have hdi : d.unop i = 1 := by
    rcases hidem (d.unop i) (by
      change d.unop i * d.unop i = d.unop i
      rw [← Pi.mul_apply, hdd]) with h | h
    · exfalso
      apply hx
      have := congrFun hXd i
      simp only [Pi.mul_apply, hXdef, Pi.single_eq_same, h, zero_mul] at this
      exact this.symm
    · exact h
  have hYd : d.unop * Y = Y := by
    funext j
    rw [Pi.mul_apply]
    by_cases hj : j = i
    · subst hj
      rw [hdi, one_mul]
    · simp [hYdef, Pi.single_eq_of_ne hj]
  have hYD : MulOpposite.op Y ∈ D := by
    have : MulOpposite.op Y = MulOpposite.op Y * d := by
      apply MulOpposite.unop_injective
      simp [hYd]
    rw [this]
    exact D.mul_mem_left _ hd
  have hne := hess (Ideal.span {MulOpposite.op Y})
    ((Ideal.span_singleton_le_iff_mem _).mpr hYD) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).1
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).2
  have hzX : z.unop = X * α.unop := by rw [← hα]; simp
  have hzY : z.unop = Y * β.unop := by rw [← hβ]; simp
  refine ⟨α.unop i, β.unop i, ?_, ?_⟩
  · have := congrFun (hzX.symm.trans hzY) i
    simpa [hXdef, hYdef] using this
  · intro h0
    apply hz0
    apply MulOpposite.unop_injective
    rw [hzX]
    funext j
    rw [Pi.mul_apply, MulOpposite.unop_zero, Pi.zero_apply]
    by_cases hj : j = i
    · subst hj
      simpa [hXdef] using h0
    · simp [hXdef, Pi.single_eq_of_ne hj]

section Nil

variable {T : Type u} [Ring T] (N : Ideal T) [N.IsTwoSided]

omit [N.IsTwoSided] in
/-- Idempotents modulo a nilpotent completely prime ideal: only `0` and `1`. -/
theorem idem_trivial {t : ℕ} (ht : N ^ t = ⊥) (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (e : T) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hnil : ∀ f : T, IsIdempotentElem f → f ∈ N → f = 0 := by
    intro f hf hfN
    refine IsIdempotentElem.eq_zero_of_isNilpotent hf ⟨t, ?_⟩
    have := Ideal.pow_mem_pow hfN t
    rwa [ht, Submodule.mem_bot] at this
  have h0 : e * (1 - e) ∈ N := by
    rw [mul_sub, mul_one, he.eq, sub_self]; exact N.zero_mem
  rcases hdom _ _ h0 with h | h
  · exact Or.inl (hnil e he h)
  · exact Or.inr (sub_eq_zero.mp (hnil _ he.one_sub h)).symm

end Nil

/-! ### Conclusions from a right PIR with all regular elements units, and from Bezout domains -/

section Concl

variable {T : Type u} [Ring T]

/-- A right PIR is right coherent and right Bezout. -/
theorem P_87_P_67_right_of_isPIR_op [IsPrincipalIdealRing Tᵐᵒᵖ] :
    P_87.right T ∧ P_67.right T := by
  refine ⟨fun I hI => ?_, (inferInstance : IsBezout Tᵐᵒᵖ)⟩
  have : Module.Finite Tᵐᵒᵖ I := Module.Finite.iff_fg.mpr hI
  exact Module.finitePresentation_of_finite _ _

/-- A right Bezout domain is right coherent and right Ore. -/
theorem P_87_P_94_right_of_isBezout_op [NoZeroDivisors T] [Nontrivial T] [IsBezout Tᵐᵒᵖ] :
    P_87.right T ∧ P_94.right T := by
  have : IsDomain T := NoZeroDivisors.to_isDomain T
  refine ⟨coherent_of_isBezout_of_fg_annihilator (R := Tᵐᵒᵖ) fun g => ?_,
    nonempty_oreSet_of_isBezout (R := Tᵐᵒᵖ)⟩
  by_cases hg : g = 0
  · refine ⟨{1}, ?_⟩
    ext r
    simp [hg]
  · have : leftAnnihilator ({g} : Set Tᵐᵒᵖ) = ⊥ := by
      ext r
      simp only [mem_leftAnnihilator_singleton, Submodule.mem_bot]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_right hg, fun h => by rw [h, zero_mul]⟩
    rw [this]
    exact Submodule.fg_bot

end Concl

/-! ### The domain case -/

section Domain

variable {T : Type u} [Ring T] [IsPrincipalIdealRing T] [NoZeroDivisors T]

/-- **Cohn's trick.**  In a right uniform left PIR domain, `a₁ T + a₂ T = c T`. -/
theorem exists_gen (huni : RightUniform T) (a₁ a₂ : T) :
    ∃ c u₁ u₂ k₁ k₂ : T, c = a₁ * u₁ + a₂ * u₂ ∧ a₁ = c * k₁ ∧ a₂ = c * k₂ := by
  by_cases ha₁ : a₁ = 0
  · exact ⟨a₂, 0, 1, 0, 1, by simp, by simp [ha₁], by simp⟩
  by_cases ha₂ : a₂ = 0
  · exact ⟨a₁, 1, 0, 1, 0, by simp, by simp, by simp [ha₂]⟩
  obtain ⟨s, t, hst, hs0⟩ := huni a₁ a₂ ha₁ ha₂
  have hs : s ≠ 0 := by rintro rfl; exact hs0 (mul_zero _)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {s, -t})).principal
  replace hd : Ideal.span {s, -t} = Ideal.span {d} := hd
  obtain ⟨x₁, hx₁⟩ := Ideal.mem_span_singleton'.mp
    (hd ▸ Ideal.subset_span (Set.mem_insert s _) : s ∈ Ideal.span {d})
  obtain ⟨x₂, hx₂⟩ := Ideal.mem_span_singleton'.mp
    (hd ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl) : -t ∈ Ideal.span {d})
  obtain ⟨y₁, y₂, hy⟩ := Ideal.mem_span_pair.mp
    (hd ▸ Ideal.mem_span_singleton_self d : d ∈ Ideal.span {s, -t})
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hx₁; exact hs hx₁.symm
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; rw [zero_mul] at hx₁; exact hs hx₁.symm
  have hyx : y₁ * x₁ + y₂ * x₂ = 1 := by
    have : (y₁ * x₁ + y₂ * x₂ - 1) * d = 0 := by
      calc (y₁ * x₁ + y₂ * x₂ - 1) * d = y₁ * (x₁ * d) + y₂ * (x₂ * d) - d := by noncomm_ring
        _ = 0 := by rw [hx₁, hx₂, hy, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd0)
  have hax : a₁ * x₁ + a₂ * x₂ = 0 := by
    have : (a₁ * x₁ + a₂ * x₂) * d = 0 := by
      calc (a₁ * x₁ + a₂ * x₂) * d = a₁ * (x₁ * d) + a₂ * (x₂ * d) := by noncomm_ring
        _ = 0 := by rw [hx₁, hx₂, hst]; noncomm_ring
    exact (mul_eq_zero.mp this).resolve_right hd0
  -- the left ideal `{v | ∃ u, u x₁ + v x₂ = 0}`
  let J : Ideal T :=
    { carrier := {v | ∃ u, u * x₁ + v * x₂ = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro v v' ⟨u, hu⟩ ⟨u', hu'⟩
        exact ⟨u + u', by rw [add_mul, add_mul, add_add_add_comm, hu, hu', add_zero]⟩
      smul_mem' := by
        rintro c v ⟨u, hu⟩
        exact ⟨c * u, by rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_add, hu, mul_zero]⟩ }
  obtain ⟨k₂, hk₂⟩ := (IsPrincipalIdealRing.principal J).principal
  replace hk₂ : J = Ideal.span {k₂} := hk₂
  obtain ⟨k₁, hk⟩ : k₂ ∈ J := hk₂ ▸ Ideal.mem_span_singleton_self k₂
  have hdec : ∀ u v : T, u * x₁ + v * x₂ = 0 → ∃ β, u = β * k₁ ∧ v = β * k₂ := by
    intro u v huv
    have hvJ : v ∈ J := ⟨u, huv⟩
    rw [hk₂] at hvJ
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hvJ
    refine ⟨β, ?_, hβ.symm⟩
    have : (u - β * k₁) * x₁ = 0 := by
      calc (u - β * k₁) * x₁ = (u * x₁ + v * x₂) - β * (k₁ * x₁ + k₂ * x₂) := by
            rw [← hβ]; noncomm_ring
        _ = 0 := by rw [huv, hk, mul_zero, sub_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx₁0)
  obtain ⟨β₁, hβ₁a, hβ₁b⟩ := hdec (1 - x₁ * y₁) (-(x₁ * y₂)) (by
    calc (1 - x₁ * y₁) * x₁ + -(x₁ * y₂) * x₂ = x₁ - x₁ * (y₁ * x₁ + y₂ * x₂) := by noncomm_ring
      _ = 0 := by rw [hyx, mul_one, sub_self])
  obtain ⟨β₂, hβ₂a, hβ₂b⟩ := hdec (-(x₂ * y₁)) (1 - x₂ * y₂) (by
    calc -(x₂ * y₁) * x₁ + (1 - x₂ * y₂) * x₂ = x₂ - x₂ * (y₁ * x₁ + y₂ * x₂) := by noncomm_ring
      _ = 0 := by rw [hyx, mul_one, sub_self])
  refine ⟨a₁ * β₁ + a₂ * β₂, β₁, β₂, k₁, k₂, rfl, ?_, ?_⟩
  · symm
    calc (a₁ * β₁ + a₂ * β₂) * k₁ = a₁ * (β₁ * k₁) + a₂ * (β₂ * k₁) := by noncomm_ring
      _ = a₁ * (1 - x₁ * y₁) + a₂ * (-(x₂ * y₁)) := by rw [← hβ₁a, ← hβ₂a]
      _ = a₁ - (a₁ * x₁ + a₂ * x₂) * y₁ := by noncomm_ring
      _ = a₁ := by rw [hax, zero_mul, sub_zero]
  · symm
    calc (a₁ * β₁ + a₂ * β₂) * k₂ = a₁ * (β₁ * k₂) + a₂ * (β₂ * k₂) := by noncomm_ring
      _ = a₁ * (-(x₁ * y₂)) + a₂ * (1 - x₂ * y₂) := by rw [← hβ₁b, ← hβ₂b]
      _ = a₂ - (a₁ * x₁ + a₂ * x₂) * y₂ := by noncomm_ring
      _ = a₂ := by rw [hax, zero_mul, sub_zero]

omit [IsPrincipalIdealRing T] [NoZeroDivisors T] in
/-- `IsBezout` from principal two-generated left ideals (no commutativity). -/
theorem isBezout_of_pair {S : Type*} [Ring S]
    (h : ∀ x y : S, (Ideal.span {x, y} : Ideal S).IsPrincipal) : IsBezout S := by
  refine ⟨fun I hI => Submodule.fg_induction (motive := fun J _ => J.IsPrincipal)
    (fun x => ⟨⟨x, rfl⟩⟩) (fun M₁ M₂ _ _ h₁ h₂ => ?_) I hI⟩
  obtain ⟨a, rfl⟩ := h₁.principal
  obtain ⟨b, rfl⟩ := h₂.principal
  have := h a b
  rwa [Ideal.span, Submodule.span_insert] at this

/-- A right uniform left PIR domain is right Bezout. -/
theorem isBezout_op_of_domain (huni : RightUniform T) : IsBezout Tᵐᵒᵖ := by
  refine isBezout_of_pair fun x y => ?_
  obtain ⟨c, u₁, u₂, k₁, k₂, hc, h1, h2⟩ := exists_gen huni x.unop y.unop
  refine ⟨⟨MulOpposite.op c, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op k₁, ?_⟩,
      Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op k₂, ?_⟩⟩
    · apply MulOpposite.unop_injective; simp [← h1]
    · apply MulOpposite.unop_injective; simp [← h2]
  · change Ideal.span {MulOpposite.op c} ≤ Ideal.span {x, y}
    rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_pair.mpr ⟨MulOpposite.op u₁, MulOpposite.op u₂, ?_⟩
    apply MulOpposite.unop_injective
    simp [hc]

end Domain

/-! ### The nilpotent case -/

section Aux

variable {T : Type u} [Ring T] (N : Ideal T) [N.IsTwoSided] {m : ℕ}

theorem top_mul_eq_zero (htop : N ^ (m + 1) = ⊥) {c s : T} (hc : c ∈ N ^ m) (hs : s ∈ N) :
    c * s = 0 := by
  have := PIRNilDomain.mul_mem_pow N hc (j := 1) (by rwa [Submodule.pow_one])
  rwa [htop, Submodule.mem_bot] at this

omit [N.IsTwoSided] in
theorem one_notMem [Nontrivial T] (htop : N ^ (m + 1) = ⊥) : (1 : T) ∉ N := by
  intro h
  have := Ideal.pow_mem_pow h (m + 1)
  rw [one_pow, htop, Submodule.mem_bot] at this
  exact one_ne_zero this

omit [N.IsTwoSided] in
theorem pow_notMem [Nontrivial T] (htop : N ^ (m + 1) = ⊥)
    (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {a : T} (ha : a ∉ N) : ∀ k : ℕ, a ^ k ∉ N
  | 0 => by rw [pow_zero]; exact one_notMem N htop
  | k + 1 => by
    rw [pow_succ]
    intro h
    rcases hdom _ _ h with h' | h'
    · exact pow_notMem htop hdom ha k h'
    · exact ha h'

end Aux

section Local

variable {T : Type u} [Ring T] [IsPrincipalIdealRing T] [Nontrivial T] (N : Ideal T)
  [N.IsTwoSided] (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ} (hm : 0 < m)
  (htop : N ^ (m + 1) = ⊥) (hne : N ^ m ≠ ⊥) (huni : RightUniform T)

include hdom hm htop hne huni

/-- **Every element outside `N` is a unit.** -/
theorem isUnit_of_notMem {a : T} (ha : a ∉ N) : IsUnit a := by
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal (N ^ m)).principal
  replace hw : N ^ m = Ideal.span {w} := hw
  have hwm : w ∈ N ^ m := by rw [hw]; exact Ideal.mem_span_singleton_self w
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hne (by rw [hw, Ideal.span_singleton_eq_bot])
  have hmN : N ^ m ≤ N := by
    calc N ^ m ≤ N ^ 1 := Ideal.pow_le_pow_right hm
      _ = N := Submodule.pow_one N
  have hreg : ∀ {b x : T}, b ∉ N → x * b = 0 → x = 0 := fun hb h =>
    PIRNilDomain.eq_zero_of_mul_eq_zero N hdom htop hb h
  -- (k1) the left annihilator of `w` kills `Nᵐ`
  have hann : ∀ u : T, u * w = 0 → ∀ c ∈ N ^ m, u * c = 0 := by
    intro u huw c hc
    rw [hw] at hc
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    by_cases hzw : z * w = 0
    · rw [hzw, mul_zero]
    obtain ⟨s, t, hst, hs0⟩ := huni w (z * w) hw0 hzw
    have ht : t ∉ N := fun htN => hs0 (by
      rw [hst]; exact top_mul_eq_zero N htop
        ((N ^ m).mul_mem_left z hwm) htN)
    refine hreg ht ?_
    calc u * (z * w) * t = u * (z * w * t) := by rw [mul_assoc]
      _ = u * w * s := by rw [← hst, mul_assoc]
      _ = 0 := by rw [huw, zero_mul]
  -- (k2) `r w ≠ 0` gives `(1 - r t) w = 0`
  have hright : ∀ r : T, r * w ≠ 0 → ∃ t, (1 - r * t) * w = 0 := by
    intro r hrw
    obtain ⟨s, t', hst, hs0⟩ := huni w (r * w) hw0 hrw
    have hs : s ∉ N := fun hsN => hs0 (top_mul_eq_zero N htop hwm hsN)
    obtain ⟨w'', hw'', hwt⟩ := PIRNilDomain.exists_eq_mul_right N hdom htop hs hm
      ((N ^ m).mul_mem_right t' hwm)
    have hrw'' : r * w'' = w := by
      refine sub_eq_zero.mp (hreg hs ?_)
      rw [sub_mul, mul_assoc, ← hwt, hst, mul_assoc, sub_self]
    rw [hw] at hw''
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hw''
    exact ⟨t, by rw [sub_mul, one_mul, mul_assoc, hrw'', sub_self]⟩
  -- (Y) `{y ∈ N | y N = 0} ⊆ Nᵐ`
  have hY : ∀ y ∈ N, (∀ n ∈ N, y * n = 0) → y ∈ N ^ m := by
    intro y _ hyN
    by_cases hy0 : y = 0
    · rw [hy0]; exact Submodule.zero_mem _
    obtain ⟨r, s, hrs, h0⟩ := huni y w hy0 hw0
    have hr : r ∉ N := fun hrN => h0 (hyN r hrN)
    obtain ⟨w', hw', hws⟩ := PIRNilDomain.exists_eq_mul_right N hdom htop hr hm
      ((N ^ m).mul_mem_right s hwm)
    have : y - w' = 0 := hreg hr (by rw [sub_mul, hrs, hws, sub_self])
    rw [sub_eq_zero.mp this]
    exact hw'
  -- (k3) no element outside `N` kills `Nᵐ`
  have hK : ∀ a : T, a ∉ N → ¬ ∀ c ∈ N ^ m, a * c = 0 := by
    intro a ha haK
    have hQ : ∀ j, j + 1 ≤ m → ∀ t ∈ N ^ (m - j), a ^ (j + 1) * t = 0 := by
      intro j
      induction j with
      | zero => intro _ t ht; rw [zero_add, pow_one]; exact haK t (by simpa using ht)
      | succ j ih =>
        intro hj t ht
        have htN : t ∈ N := by
          have : N ^ (m - (j + 1)) ≤ N ^ 1 := Ideal.pow_le_pow_right (by omega)
          have := this ht
          rwa [Submodule.pow_one] at this
        have hsN : a ^ (j + 1) * t ∈ N := N.mul_mem_left _ htN
        have hsW : a ^ (j + 1) * t ∈ N ^ m := by
          refine hY _ hsN fun n hn => ?_
          rw [mul_assoc]
          refine ih (by omega) _ ?_
          have := PIRNilDomain.mul_mem_pow N ht (j := 1) (by rwa [Submodule.pow_one])
          rwa [show m - (j + 1) + 1 = m - j by omega] at this
        rw [pow_succ', mul_assoc]
        exact haK _ hsW
    have ham : ∀ t ∈ N, a ^ m * t = 0 := by
      intro t ht
      have := hQ (m - 1) (by omega) t (by rwa [show m - (m - 1) = 1 by omega, Submodule.pow_one])
      rwa [show m - 1 + 1 = m by omega] at this
    have ham0 : a ^ m ≠ 0 := fun h => pow_notMem N htop hdom ha m (h ▸ N.zero_mem)
    obtain ⟨x, s, hxs, h0⟩ := huni (a ^ m) w ham0 hw0
    have hxN : x ∈ N := by
      have : a ^ m * x ∈ N := hmN (by rw [hxs]; exact (N ^ m).mul_mem_right s hwm)
      exact (hdom _ _ this).resolve_left (pow_notMem N htop hdom ha m)
    exact h0 (ham x hxN)
  -- right inverses
  have hrinv : ∀ a : T, a ∉ N → ∃ b, a * b = 1 := by
    intro a ha
    have := hK a ha
    push Not at this
    obtain ⟨c, hc, hac⟩ := this
    rw [hw] at hc
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    obtain ⟨t, ht⟩ := hright (a * z) (by rwa [mul_assoc])
    have hkill := hann _ ht
    have hmemN : 1 - a * z * t ∈ N := by
      by_contra hn
      exact hK _ hn hkill
    have hnil : IsNilpotent (1 - a * z * t) := ⟨m + 1, by
      have := Ideal.pow_mem_pow hmemN (m + 1)
      rwa [htop, Submodule.mem_bot] at this⟩
    obtain ⟨u, hu⟩ := hnil.isUnit_one_sub
    rw [sub_sub_cancel] at hu
    refine ⟨z * t * ↑u⁻¹, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← hu, Units.mul_inv]
  obtain ⟨b, hab⟩ := hrinv a ha
  have hb : b ∉ N := fun hbN => one_notMem N htop (hab ▸ N.mul_mem_left a hbN)
  obtain ⟨c, hbc⟩ := hrinv b hb
  have hac : a = c := by
    calc a = a * (b * c) := by rw [hbc, mul_one]
      _ = c := by rw [← mul_assoc, hab, one_mul]
  exact ⟨⟨a, b, hab, by rw [hac]; exact hbc⟩, rfl⟩

/-- **The right ideals are the powers of `N`**: a right uniform left PIR with a nonzero nilpotent
completely prime ideal is a right PIR. -/
theorem isPrincipalIdealRing_op : IsPrincipalIdealRing Tᵐᵒᵖ := by
  have hunit := fun {a : T} (ha : a ∉ N) => isUnit_of_notMem N hdom hm htop hne huni ha
  obtain ⟨a₀, ha₀⟩ := (IsPrincipalIdealRing.principal N).principal
  replace ha₀ : N = Ideal.span {a₀} := ha₀
  have hN1 : N ^ 1 = Ideal.span {a₀} := by rw [Submodule.pow_one]; exact ha₀
  have hspan : ∀ k : ℕ, N ^ k = Ideal.span {a₀ ^ k} := by
    intro k
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, pow_zero, Ideal.span_singleton_one]
    | succ k ih => rw [PIRNilDomain.pow_add_eq_span N ih hN1, pow_succ]
  have hmemk : ∀ k, a₀ ^ k ∈ N ^ k := fun k => by rw [hspan k]; exact Ideal.mem_span_singleton_self _
  have hne0 : ∀ k, k ≤ m → a₀ ^ k ≠ 0 := by
    intro k hk h
    apply hne
    rw [eq_bot_iff]
    calc N ^ m ≤ N ^ k := Ideal.pow_le_pow_right hk
      _ = ⊥ := by rw [hspan k, h, Ideal.span_singleton_eq_bot.mpr rfl]
  -- descent: `z ∈ Nᵏ`, `z a₀ ∈ Nᵏ⁺²`, `k + 1 ≤ m` ⟹ `z ∈ Nᵏ⁺¹`
  have hdesc : ∀ k, k + 1 ≤ m → ∀ z ∈ N ^ k, z * a₀ ∈ N ^ (k + 2) → z ∈ N ^ (k + 1) := by
    intro k hk z hz hza
    rw [hspan k] at hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [hspan (k + 2)] at hza
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hza
    have hc : c - e * a₀ ∈ N := by
      by_contra hn
      apply hne0 (k + 1) hk
      obtain ⟨u, hu⟩ := hunit hn
      have he' : e * a₀ ^ (k + 1 + 1) = c * a₀ ^ k * a₀ := he
      have h0 : (c - e * a₀) * a₀ ^ (k + 1) = 0 := by
        rw [sub_mul, mul_assoc e, ← pow_succ', pow_succ a₀ k, ← mul_assoc, ← he', sub_self]
      rw [← hu] at h0
      have := congrArg (fun x : T => (↑u⁻¹ : T) * x) h0
      simpa [← mul_assoc] using this
    have hcN : c ∈ N := by
      have := N.add_mem hc (N.mul_mem_left e (ha₀ ▸ Ideal.mem_span_singleton_self a₀))
      rwa [sub_add_cancel] at this
    have := PIRNilDomain.mul_mem_pow N (i := 1) (by rwa [Submodule.pow_one]) (hmemk k)
    rwa [add_comm 1 k] at this
  -- `t a₀ᵏ ≡ a₀ᵏ s (mod Nᵏ⁺¹)` for `1 ≤ k ≤ m`
  have hS : ∀ j k, k + j = m → 0 < k → ∀ t : T, ∃ s, t * a₀ ^ k - a₀ ^ k * s ∈ N ^ (k + 1) := by
    intro j
    induction j with
    | zero =>
      intro k hkj _ t
      rw [add_zero] at hkj
      subst hkj
      by_cases h0 : t * a₀ ^ k = 0
      · exact ⟨0, by rw [h0, mul_zero, sub_zero]; exact Submodule.zero_mem _⟩
      obtain ⟨x, y, hxy, hx0⟩ := huni (a₀ ^ k) (t * a₀ ^ k) (hne0 k le_rfl) h0
      have hy : y ∉ N := fun hyN => hx0 (by
        rw [hxy]
        exact top_mul_eq_zero N htop ((N ^ k).mul_mem_left t (hmemk k)) hyN)
      obtain ⟨u, rfl⟩ := hunit hy
      refine ⟨x * ↑u⁻¹, ?_⟩
      have : t * a₀ ^ k = a₀ ^ k * (x * ↑u⁻¹) := by
        rw [← mul_assoc, hxy, mul_assoc, Units.mul_inv, mul_one]
      rw [this, sub_self]
      exact Submodule.zero_mem _
    | succ j ih =>
      intro k hkj hk t
      obtain ⟨s, hs⟩ := ih (k + 1) (by omega) (by omega) t
      obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp
        (ha₀ ▸ N.mul_mem_right s (ha₀ ▸ Ideal.mem_span_singleton_self a₀ : a₀ ∈ N) :
          a₀ * s ∈ Ideal.span {a₀})
      refine ⟨s', hdesc k (by omega) _ ?_ ?_⟩
      · exact sub_mem ((N ^ k).mul_mem_left t (hmemk k)) ((N ^ k).mul_mem_right s' (hmemk k))
      · have : (t * a₀ ^ k - a₀ ^ k * s') * a₀ = t * a₀ ^ (k + 1) - a₀ ^ (k + 1) * s := by
          rw [sub_mul, mul_assoc, ← pow_succ, mul_assoc, hs', ← mul_assoc, ← pow_succ]
        rw [this]
        exact hs
  -- `Nᵏ = a₀ᵏ T`
  have hreq : ∀ j k, k + j = m + 1 → ∀ x ∈ N ^ k, ∃ s, x = a₀ ^ k * s := by
    intro j
    induction j with
    | zero =>
      intro k hkj x hx
      rw [add_zero] at hkj
      subst hkj
      rw [htop, Submodule.mem_bot] at hx
      exact ⟨0, by rw [hx, mul_zero]⟩
    | succ j ih =>
      intro k hkj x hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨x, by rw [pow_zero, one_mul]⟩
      rw [hspan k] at hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      obtain ⟨s, hs⟩ := hS (m - k) k (by omega) hk c
      obtain ⟨s'', hs''⟩ := ih (k + 1) (by omega) _ hs
      refine ⟨s + a₀ * s'', ?_⟩
      rw [mul_add, ← mul_assoc, ← pow_succ, ← hs'', add_sub_cancel]
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hP : ∃ j, ∃ x : T, MulOpposite.op x ∈ I ∧ x ∉ N ^ j :=
    ⟨m + 1, x₀.unop, by simpa using hx₀, by
      rw [htop, Submodule.mem_bot]; simpa using hx₀0⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    obtain ⟨x, -, hx⟩ := Nat.find_spec hP
    rw [h0] at hx
    exact hx (PIRNilDomain.mem_pow_zero N x)
  have hall : ∀ x : T, MulOpposite.op x ∈ I → x ∈ N ^ k := by
    intro x hx
    have := Nat.find_min hP (show k < Nat.find hP by omega)
    push Not at this
    exact this x hx
  obtain ⟨x, hxI, hx⟩ := Nat.find_spec hP
  rw [hk] at hx
  obtain ⟨u, rfl⟩ := hreq (m + 1 - k) k (by
    have := PIRNilDomain.le_of_mem_notMem N htop (hall x hxI) hx
    omega) x (hall x hxI)
  have hu : u ∉ N := fun huN => hx (by
    have := PIRNilDomain.mul_mem_pow N (hmemk k) (j := 1) (by rwa [Submodule.pow_one])
    exact this)
  obtain ⟨v, rfl⟩ := hunit hu
  have hgen : MulOpposite.op (a₀ ^ k) ∈ I := by
    have := I.mul_mem_left (MulOpposite.op (↑v⁻¹ : T)) hxI
    have e : MulOpposite.op (↑v⁻¹ : T) * MulOpposite.op (a₀ ^ k * ↑v) =
        MulOpposite.op (a₀ ^ k) := by
      apply MulOpposite.unop_injective
      simp [mul_assoc]
    rwa [e] at this
  refine ⟨⟨MulOpposite.op (a₀ ^ k), le_antisymm (fun y hy => ?_) ?_⟩⟩
  · obtain ⟨s, hs⟩ := hreq (m + 1 - k) k (by
      have := PIRNilDomain.le_of_mem_notMem N htop (hall _ hxI) hx
      omega) y.unop (hall y.unop (by simpa using hy))
    refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op s, ?_⟩
    apply MulOpposite.unop_injective
    simp [hs]
  · change Ideal.span {MulOpposite.op (a₀ ^ k)} ≤ I
    rw [Ideal.span_singleton_le_iff_mem]
    exact hgen

/-- **The nilpotent case**: right coherent, right Bezout, right Ore. -/
theorem concl_local : P_87.right T ∧ P_67.right T ∧ P_94.right T := by
  have := isPrincipalIdealRing_op N hdom hm htop hne huni
  obtain ⟨h87, h67⟩ := P_87_P_67_right_of_isPIR_op (T := T)
  refine ⟨h87, h67, (P_94_left_right_of_forall_isUnit fun s hs => ?_).2⟩
  refine isUnit_of_notMem N hdom hm htop hne huni fun hsN => ?_
  have h0 : (1 : T) * s ^ (m + 1) = 0 := by
    have := Ideal.pow_mem_pow hsN (m + 1)
    rw [htop, Submodule.mem_bot] at this
    rw [this, mul_zero]
  have := (mem_nonZeroDivisors_iff.mp (pow_mem hs (m + 1))).2 1 h0
  exact one_ne_zero this

end Local

/-- **Factor level**: a right uniform primary factor is right coherent, right Bezout and right
Ore. -/
theorem concl_factor {T : Type u} [Ring T] [IsPrincipalIdealRing T] [Nontrivial T] (Q : Ideal T)
    [Q.IsTwoSided] {t : ℕ} (ht : Q ^ t = ⊥) (hdom : ∀ a b : T, a * b ∈ Q → a ∈ Q ∨ b ∈ Q)
    (huni : RightUniform T) : P_87.right T ∧ P_67.right T ∧ P_94.right T := by
  obtain ⟨m, htop, hne⟩ := PIRNIDecomposition.exists_top_pow ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_add, Submodule.pow_one] at htop
    have : NoZeroDivisors T := ⟨fun {a b} hab => by
      have := hdom a b (by rw [hab]; exact Q.zero_mem)
      simpa [htop] using this⟩
    have : IsBezout Tᵐᵒᵖ := isBezout_op_of_domain huni
    obtain ⟨h87, h94⟩ := P_87_P_94_right_of_isBezout_op (T := T)
    exact ⟨h87, this, h94⟩
  · exact concl_local Q hdom hm htop hne huni

end DartLean.PIRUniform
