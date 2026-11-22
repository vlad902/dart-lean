module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.Modules.ProjectiveIdealRegular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100617` — commutative ∧ orthogonally finite ∧ hereditary ⟹ regular

**Proof.**  Let `R` be commutative, orthogonally finite and hereditary (every ideal projective).
1. *Noetherian.*  With no infinite orthogonal family of nonzero idempotents, `1` is the (finite)
   sum of the primitive idempotents `a` of `R` (`FPFGoldie.eq_sum_isHAtom` with `G = 1`).  Fix an
   ideal `I` and such an `a`.  If `a x ≠ 0` for some `x ∈ I`, then `c = a x + (1 - a)` is a
   non-zero-divisor in `K = I + (1 - a)`: the projective cyclic ideal `R (a x)` gives an idempotent
   `t` with `t (a x) = a x` and `ann (a x) ⊆ ann t`; primitivity forces `t a = a`, and `y c = 0`
   gives `y = y a` and `y (a x) = 0`, so `y = y t a = 0`.  A projective ideal containing a
   non-zero-divisor is finitely generated (`fg_of_projective_of_regular_mem`), so `K` and hence
   `a K = a I` are finitely generated; if `a I = 0` this is trivial.  So `I = Σₐ a I` is finitely
   generated.  (Equivalently: `R` is a finite product of connected hereditary rings, each a field
   or a Dedekind domain.)
2. *Regular.*  Every `R_p` is again hereditary, hence a local principal ideal domain
   (`ExcellenceRulesBasic.isPrincipalIdealRing_of_isLocalRing_of_hereditary`), hence a regular
   local ring.

No literature source is known for the rule as stated; the decomposition into Dedekind domains and fields is folklore.  Orthogonal
finiteness cannot be dropped: a countable non-Noetherian von Neumann regular ring is hereditary
(its ideals are countably generated) but not Noetherian, hence not regular.  `T_100617` matches
the LOG row (side `2` for hereditary); `T_100617_right` is its mirror.
-/

namespace HereditaryOrthFinite

open FPFGoldie

variable {R : Type u} [CommRing R]

theorem isAbelianIdem_one : IsAbelianIdem (1 : R) := fun f _ _ _ s => by
  rw [one_mul, mul_one, mul_comm]

/-- An orthogonally finite commutative ring has no infinite orthogonal family of nonzero
idempotents, in the form used by `FPFGoldie`. -/
theorem hno_of_P_39 (h39 : P_39 R) : ∀ h : ℕ → R, (∀ n, IsHIdem 1 (h n)) → (∀ n, h n ≠ 0) →
    ¬ ∀ i j, i ≠ j → h i * h j = 0 :=
  fun h hh h0 horth => h39 ⟨h, ⟨fun n => (hh n).1, fun i j hij => horth i j hij⟩, h0⟩

/-- Over a hereditary commutative ring, a primitive idempotent `a` and `x` with `a x ≠ 0` give the
non-zero-divisor `a x + (1 - a)`. -/
theorem regular_of_isHAtom (hher : ∀ I : Ideal R, Module.Projective R I) {a x : R}
    (ha : IsHAtom 1 a) (hz : a * x ≠ 0) (y : R) (hy : y * (a * x + (1 - a)) = 0) : y = 0 := by
  have hidem : a * a = a := ha.1.1.eq
  obtain ⟨z, hzdef⟩ : ∃ z, z = a * x := ⟨_, rfl⟩
  rw [← hzdef] at hz
  -- the projective cyclic ideal `R z` splits off `R → R z`
  let π : R →ₗ[R] Ideal.span ({z} : Set R) :=
    LinearMap.toSpanSingleton R _ ⟨z, Ideal.mem_span_singleton_self z⟩
  have hπ : Function.Surjective π := by
    rintro ⟨w, hw⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨r, Subtype.ext (by simp [π, smul_eq_mul])⟩
  have : Module.Projective R (Ideal.span ({z} : Set R)) := hher _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  set t : R := s ⟨z, Ideal.mem_span_singleton_self z⟩ with htdef
  have htz : t * z = z := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs ⟨z, Ideal.mem_span_singleton_self z⟩)
    simpa [π, smul_eq_mul] using this
  have hann : ∀ r : R, r * z = 0 → r * t = 0 := by
    intro r hr
    have h0 : r • (⟨z, Ideal.mem_span_singleton_self z⟩ : Ideal.span ({z} : Set R)) = 0 :=
      Subtype.ext (by simpa [smul_eq_mul] using hr)
    have := congrArg s h0
    rwa [map_smul, map_zero, smul_eq_mul, ← htdef] at this
  have ht : t * t = t := by
    have h1 : (1 - t) * t = 0 := hann _ (by linear_combination -htz)
    linear_combination -h1
  -- primitivity: `t a ∈ {0, a}`, and `t a = 0` would kill `z`
  have hta : t * a = a := by
    have hk : IsHIdem 1 (t * a) := ⟨by
        change t * a * (t * a) = t * a
        linear_combination (a * a) * ht + t * hidem, by rw [one_mul], by rw [mul_one]⟩
    rcases ha.2.2 _ hk (by rw [mul_assoc, hidem]) with h | h
    · exfalso; apply hz
      rw [← htz, hzdef, ← mul_assoc, h, zero_mul]
    · exact h
  have hy1 : y * (1 - a) = 0 := by linear_combination (1 - a) * hy + y * (x - 1) * hidem
  have hyz : y * z = 0 := by
    rw [hzdef]; linear_combination a * hy + y * (1 - x) * hidem
  have hyt := hann y hyz
  linear_combination hy1 - y * hta + a * hyt

/-- **Core of T_100617, Noetherian half.**  An orthogonally finite hereditary commutative ring is
Noetherian. -/
theorem isNoetherianRing (h39 : P_39 R) (hher : ∀ I : Ideal R, Module.Projective R I) :
    IsNoetherianRing R := by
  classical
  have hG : IsAbelianIdem (1 : R) := isAbelianIdem_one
  have hno := hno_of_P_39 h39
  set F := (finite_isHAtom hG hno).toFinset with hF
  have hFat : ∀ a ∈ F, IsHAtom (1 : R) a := fun a ha => (finite_isHAtom hG hno).mem_toFinset.1 ha
  have hsum : (1 : R) = ∑ a ∈ F, a := eq_sum_isHAtom hG hno IsIdempotentElem.one
  refine (isNoetherianRing_iff_ideal_fg R).mpr fun I => ?_
  let J : R → Ideal R := fun a => Ideal.span {a} * (I ⊔ Ideal.span {1 - a})
  have hJle : ∀ a ∈ F, J a ≤ I := by
    intro a ha
    have hidem : a * a = a := (hFat a ha).1.1.eq
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨i, hi, w, hw, rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    have : c * a * (i + d * (1 - a)) = (c * a) * i := by linear_combination -(c * d * hidem)
    rw [this]
    exact I.mul_mem_left _ hi
  have hIle : I ≤ F.sup J := by
    intro x hx
    have hx' : x = ∑ a ∈ F, a * x := by rw [← Finset.sum_mul, ← hsum, one_mul]
    rw [hx']
    refine Submodule.sum_mem _ fun a ha => Finset.le_sup (f := J) ha ?_
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) (Submodule.mem_sup_left hx)
  have hIeq : I = F.sup J := le_antisymm hIle (Finset.sup_le hJle)
  rw [hIeq]
  refine Submodule.fg_finset_sup F J fun a ha => ?_
  by_cases hex : ∃ x ∈ I, a * x ≠ 0
  · obtain ⟨x, hxI, hax⟩ := hex
    have hK : (I ⊔ Ideal.span {1 - a}).FG :=
      fg_of_projective_of_regular_mem _ (hher _)
        (Submodule.add_mem _ (Submodule.mem_sup_left (I.mul_mem_left a hxI))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))
        (regular_of_isHAtom hher (hFat a ha) hax)
    exact Submodule.FG.mul (Submodule.fg_span_singleton a) hK
  · push Not at hex
    have hidem : a * a = a := (hFat a ha).1.1.eq
    have : J a = ⊥ := by
      refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr s hs => ?_)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      obtain ⟨i, hi, w, hw, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      rw [Submodule.mem_bot]
      linear_combination c * hex i hi - c * d * hidem
    rw [this]
    exact Submodule.fg_bot

/-- **Core of T_100617.**  An orthogonally finite hereditary commutative ring is regular. -/
theorem isRegularRing (h39 : P_39 R) (hher : ∀ I : Ideal R, Module.Projective R I) :
    IsRegularRing R := by
  have : IsNoetherianRing R := isNoetherianRing h39 hher
  refine isRegularRing_iff.mpr fun p _ => ?_
  obtain ⟨hdom, hpid⟩ := ExcellenceRulesBasic.isPrincipalIdealRing_of_isLocalRing_of_hereditary
    (ExcellenceRulesBasic.hereditary_localization hher p)
  infer_instance

end HereditaryOrthFinite

variable {R : Type u} [Ring R]

/-- **T_100617** (matching `T_100617/LOG.yaml`, side codes `0:1 ∧ 0:39 ∧ 2:70 ⟹ 0:116`):
*commutative ∧ orthogonally finite ∧ hereditary ⟹ regular.* -/
@[dart_ring_theorem]
theorem T_100617 : P_1 R ∧ P_39 R ∧ P_70.left R → P_116 R := by
  rintro ⟨h1, h39, h70⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, HereditaryOrthFinite.isRegularRing h39 h70⟩

/-- **T_100617, mirror** (side codes `0:1 ∧ 0:39 ∧ 3:70 ⟹ 0:116`). -/
theorem T_100617_right : P_1 R ∧ P_39 R ∧ P_70.right R → P_116 R := by
  rintro ⟨h1, h39, h70⟩
  exact (SymmetricRingProperty.symmetric_iff R P_116).mpr (T_100617 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff R P_1).mp h1,
      (SymmetricRingProperty.symmetric_iff R P_39).mp h39, h70⟩)

end DartLean
