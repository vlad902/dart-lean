module

public import DartLean.Slop.ChainConditions.GinnMoss
public import DartLean.Slop.Dimension.KrullDeviation
public import DartLean.Slop.PI.CauchonFBN
public import DartLean.Slop.RingTheorems.T_100072
public import DartLean.Slop.RingTheorems.T_49
public import Mathlib.RingTheory.Length

@[expose] public section

/-! # Top regular left principal ideal rings have ACC on right annihilators

The left principal ideal hypothesis gives left Noetherianity, so top regularity suffices for
semilocality. For a critical target, a finite sequence of strict kernel intersections gives
a diagonal image meeting every coordinate axis. Passing from one coordinate to the next cannot
remove an earlier axis: this would make its nonzero image a proper quotient of a submodule of the
critical target. The cyclic subquotient containing these axes has simple quotients in every
coordinate, and their number is bounded by the length of the semisimple top. Stability extends
from critical targets by passing to a critical submodule and its quotient.

The argument uses Gabriel–Rentschler deviation, as in Goodearl–Warfield, *An Introduction to
Noncommutative Noetherian Rings*, 2nd ed., Chapter 15. No source was found stating this rule. -/

namespace DartLean
namespace SemilocalPIRAnnihilators

open KrullDev CauchonFBN

universe u

variable {R : Type u} [Ring R]
variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def Small (α : Ordinal.{u}) {P : Type u} [PartialOrder P] (A B : P) : Prop :=
  B ≤ A ∨ ∃ β < α, KLE β A B

private def Critical (α : Ordinal.{u}) (B V : Submodule R M) : Prop :=
  (∀ U, B < U → U ≤ V → ¬ Small α B U) ∧
  (∀ U, B < U → U ≤ V → Small α U V)

private theorem exists_critical [IsNoetherian R M] (B : Submodule R M) (hB : B ≠ ⊤) :
    ∃ V, B < V ∧ ∃ α, Critical α B V := by
  have hex : ∃ α : Ordinal.{u}, ∃ V : Submodule R M, B < V ∧ KLE α B V := by
    obtain ⟨α, ha⟩ := exists_KLE (⊤ : Submodule R M) B le_top
    exact ⟨α, ⊤, lt_top_iff_ne_top.mpr hB, ha⟩
  obtain ⟨α, ⟨V, hBV, hα⟩, hmin⟩ :=
    (wellFounded_lt (α := Ordinal.{u})).has_min {α | ∃ V, B < V ∧ KLE α B V} hex
  let S := Set.Ioc B V
  let rel : S → S → Prop := fun X Y => X.val < Y.val ∧ ¬ Small α X.val Y.val
  have hwf : WellFounded rel := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    rw [KLE_iff] at hα
    obtain ⟨n, hn⟩ := hα (fun n => (f n).val)
      (antitone_nat_of_succ_le fun i => (hf i).1.le)
      (fun i => ⟨(f i).property.1.le, (f i).property.2⟩)
    rcases hn n le_rfl with h | ⟨β, hb, h⟩
    · exact (hf n).2 (Or.inl h)
    · exact (hf n).2 (Or.inr ⟨β, hb, h⟩)
  obtain ⟨W, _, hW⟩ := hwf.has_min (Set.univ : Set S) ⟨⟨V, hBV, le_rfl⟩, trivial⟩
  refine ⟨W.val, W.property.1, α, ?_, ?_⟩
  · intro U hU _ hsmall
    rcases hsmall with h | ⟨β, hβ, hdev⟩
    · exact hU.not_ge h
    · exact hmin β ⟨U, hU, hdev⟩ hβ
  · intro U hU hUW
    by_cases h : W.val ≤ U
    · exact Or.inl h
    · by_contra hn
      exact hW ⟨U, hU, hUW.trans W.property.2⟩ trivial ⟨lt_of_le_not_ge hUW h, hn⟩

private theorem small_map_iff {α : Ordinal.{u}} (f : M →ₗ[R] N)
    (A B : Submodule R M) (hker : LinearMap.ker f ≤ A) (hAB : A ≤ B) :
    Small α (A.map f) (B.map f) ↔ Small α A B := by
  have hcmp : ∀ X Y : Submodule R M, A ≤ X → A ≤ Y → (X.map f ≤ Y.map f ↔ X ≤ Y) := by
    intro X Y _ hY
    rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq, sup_eq_left.mpr (hker.trans hY)]
  constructor
  · rintro (h | ⟨β, hb, h⟩)
    · exact Or.inl ((hcmp B A hAB le_rfl).mp h)
    · exact Or.inr ⟨β, hb, KLE.of_embedding (Submodule.map f) β A B _ _
        (fun X Y hX _ hY _ => hcmp X Y hX hY)
        (fun X hX hXB => ⟨Submodule.map_mono hX, Submodule.map_mono hXB⟩) h⟩
  · rintro (h | ⟨β, hb, h⟩)
    · exact Or.inl (Submodule.map_mono h)
    · have hback : ∀ X : Submodule R N, X ≤ B.map f → (X.comap f).map f = X := by
        intro X hX
        rw [Submodule.map_comap_eq, inf_eq_right.mpr (hX.trans LinearMap.map_le_range)]
      refine Or.inr ⟨β, hb, KLE.of_embedding (Submodule.comap f) β _ _ A B
        (fun X Y _ hX _ hY => ⟨fun hXY => by
          rw [← hback X hX, ← hback Y hY]
          exact Submodule.map_mono hXY, Submodule.comap_mono⟩)
        (fun X hAX hXB => ⟨(Submodule.map_le_iff_le_comap.mp hAX),
          (Submodule.comap_mono hXB).trans (by
            rw [Submodule.comap_map_eq, sup_eq_left.mpr (hker.trans hAB)])⟩) h⟩

private theorem critical_quotient {α : Ordinal.{u}} {B V : Submodule R M}
    (hB : B ≤ V) (hc : Critical α B V) :
    Critical α (⊥ : Submodule R (V ⧸ B.comap V.subtype)) ⊤ := by
  let K := B.comap V.subtype
  let f := K.mkQ
  let g := V.subtype
  have hBmap : K.map g = B := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hB]
  have hVmap : (⊤ : Submodule R V).map g = V := by simp [g]
  have transfer (U : Submodule R (V ⧸ K)) :
      K.map g ≤ (U.comap f).map g ∧ (U.comap f).map g ≤ V := by
    exact ⟨Submodule.map_mono (K.le_comap_mkQ U), Submodule.map_subtype_le _ _⟩
  have hstrict (U : Submodule R (V ⧸ K)) (hU : ⊥ < U) :
      B < (U.comap f).map g := by
    rw [← hBmap, Submodule.map_lt_map_iff_of_injective Subtype.val_injective]
    have h := (Submodule.comapMkQOrderEmbedding K).strictMono hU
    simpa [f, Submodule.comap_bot, Submodule.ker_mkQ] using h
  have hker : LinearMap.ker f = K := Submodule.ker_mkQ _
  have hker' : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hu (U : Submodule R (V ⧸ K)) : (U.comap f).map f = U :=
    Submodule.map_comap_eq_of_surjective K.mkQ_surjective U
  have hk : K.map f = ⊥ := by simp [f]
  have ht : (⊤ : Submodule R V).map f = ⊤ :=
    Submodule.map_top f ▸ LinearMap.range_eq_top.mpr K.mkQ_surjective
  constructor
  · intro U hU _ hsmall
    have hlow : K ≤ U.comap f := K.le_comap_mkQ U
    have h₁ := (small_map_iff f K (U.comap f) hker.le hlow).mp (by rwa [hk, hu])
    have h₂ := (small_map_iff g K (U.comap f) (by rw [hker']; exact bot_le) hlow).mpr h₁
    rw [hBmap] at h₂
    exact hc.1 _ (hstrict U hU) (transfer U).2 h₂
  · intro U hU _
    have h := hc.2 _ (hstrict U hU) (transfer U).2
    have h' : Small α ((U.comap f).map g) ((⊤ : Submodule R V).map g) := hVmap.symm ▸ h
    have h₁ := (small_map_iff g (U.comap f) ⊤ (by rw [hker']; exact bot_le) le_top).mp h'
    have h₂ := (small_map_iff f (U.comap f) ⊤ (hker.le.trans (K.le_comap_mkQ U)) le_top).mpr h₁
    rwa [hu, ht] at h₂

private theorem exists_separating_element {α : Ordinal.{u}}
    (hc : Critical α (⊥ : Submodule R N) ⊤) (f g : M →ₗ[R] N)
    (hf : ∃ a, f a ≠ 0) (hg : ∃ a, f a = 0 ∧ g a ≠ 0) :
    ∃ a, f a ≠ 0 ∧ g a = 0 := by
  by_contra! h
  have hker : LinearMap.ker g ≤ LinearMap.ker f := fun a ha =>
    LinearMap.mem_ker.mpr (by by_contra hn; exact h a hn (LinearMap.mem_ker.mp ha))
  have hf' : ⊥ < LinearMap.range f := by
    obtain ⟨a, ha⟩ := hf
    exact bot_lt_iff_ne_bot.mpr fun he => ha (by
      have hm := LinearMap.mem_range_self f a
      rwa [he, Submodule.mem_bot] at hm)
  have hg' : ⊥ < (LinearMap.ker f).map g := by
    obtain ⟨a, ha, hag⟩ := hg
    exact bot_lt_iff_ne_bot.mpr fun he => hag (by
      have hm := Submodule.mem_map_of_mem (f := g) (LinearMap.mem_ker.mpr ha)
      rwa [he, Submodule.mem_bot] at hm)
  have hsmall : Small α ((LinearMap.ker f).map g) (LinearMap.range g) := by
    rcases hc.2 _ hg' le_top with h' | ⟨β, hb, h'⟩
    · exact Or.inl (le_top.trans h')
    · exact Or.inr ⟨β, hb, h'.sub le_rfl le_top⟩
  have hs : Small α (LinearMap.ker f) ⊤ :=
    (small_map_iff g _ _ hker le_top).mp (by rwa [Submodule.map_top])
  have hs' := (small_map_iff f _ ⊤ le_rfl le_top).mpr hs
  have hmap : (LinearMap.ker f).map f = ⊥ := by
    rw [← Submodule.comap_bot, Submodule.map_comap_eq, inf_bot_eq]
  rw [hmap, Submodule.map_top] at hs'
  exact hc.1 _ hf' le_top hs'

private theorem exists_axis_elements {α : Ordinal.{u}}
    (hc : Critical α (⊥ : Submodule R M) ⊤) (x : ℕ → M)
    (hx : ∀ n, ∃ a : R, (∀ j < n, a • x j = 0) ∧ a • x n ≠ 0) :
    ∀ n i, i < n → ∃ a : R, a • x i ≠ 0 ∧ ∀ j < n, j ≠ i → a • x j = 0 := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases he : i = n
    · subst i
      obtain ⟨a, ha, hn⟩ := hx n
      exact ⟨a, hn, fun j hj hji => ha j (by omega)⟩
    · let W : Ideal R := ⨅ j : {j : ℕ // j < n ∧ j ≠ i},
        LinearMap.ker (LinearMap.toSpanSingleton R M (x j))
      have hW (a : R) : a ∈ W ↔ ∀ j < n, j ≠ i → a • x j = 0 := by
        simp [W]
      let f := (LinearMap.toSpanSingleton R M (x i)).comp W.subtype
      let g := (LinearMap.toSpanSingleton R M (x n)).comp W.subtype
      obtain ⟨a, ha, haz⟩ := ih i (by omega)
      obtain ⟨b, hbz, hb⟩ := hx n
      obtain ⟨c, hc₀, hcn⟩ := exists_separating_element hc f g
        ⟨⟨a, (hW a).mpr haz⟩, ha⟩
        ⟨⟨b, (hW b).mpr fun j hj _ => hbz j hj⟩, hbz i (by omega), hb⟩
      refine ⟨c, hc₀, fun j hj hji => ?_⟩
      by_cases hjn : j = n
      · subst j
        exact hcn
      · exact (hW c).mp c.property j (by omega) hji

private theorem axis_length_bound [IsPrincipalIdealRing R] [IsNoetherian R M]
    {n : ℕ} (x : Fin n → M) (haxis : ∀ i, ∃ a : R, a • x i ≠ 0 ∧
      ∀ j, j ≠ i → a • x j = 0) :
    (n : ℕ∞) ≤ Module.length R (R ⧸ Ring.jacobson R) := by
  classical
  choose a ha haz using haxis
  let U (i : Fin n) : Submodule R M := Submodule.span R {a i • x i}
  let φ : R →ₗ[R] (Fin n → M) := LinearMap.pi fun i => LinearMap.toSpanSingleton R M (x i)
  let E : Submodule R (Fin n → M) := Submodule.pi Set.univ U
  have axes (i : Fin n) (y : M) (hy : y ∈ U i) : Pi.single i y ∈ LinearMap.range φ := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨r * a i, funext fun j => ?_⟩
    change (r * a i) • x j = (Pi.single i (r • (a i • x i)) : Fin n → M) j
    rw [mul_smul]
    by_cases h : j = i
    · subst j; simp
    · rw [haz i j h, smul_zero, Pi.single_eq_of_ne h]
  have hE : E ≤ LinearMap.range φ := by
    intro y hy
    have hh := Submodule.mem_pi.mp hy
    have hsum : (∑ i : Fin n, Pi.single i (y i)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ => axes i (y i) (hh i (Set.mem_univ _))
  let I : Ideal R := E.comap φ
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal I).principal
  have hrI : r ∈ I := hr ▸ Ideal.mem_span_singleton_self r
  let b (i : Fin n) : U i := ⟨φ r i, Submodule.mem_pi.mp hrI i (Set.mem_univ _)⟩
  let f : R →ₗ[R] (∀ i, U i) := LinearMap.toSpanSingleton R _ b
  have hf : Function.Surjective f := by
    intro z
    let y : Fin n → M := fun i => z i
    have hy : y ∈ E := Submodule.mem_pi.mpr fun i _ => (z i).property
    obtain ⟨s, hs⟩ := hE hy
    have hsI : s ∈ I := Submodule.mem_comap.mpr (hs.symm ▸ hy)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hr ▸ hsI)
    refine ⟨t, funext fun i => Subtype.ext ?_⟩
    change t • φ r i = y i
    change φ (t • r) = y at hs
    rw [map_smul] at hs
    exact congrFun hs i
  have nontriv (i : Fin n) : Nontrivial (U i) :=
    ⟨⟨⟨a i • x i, Submodule.mem_span_singleton_self _⟩, 0,
      fun h => ha i (congrArg Subtype.val h)⟩⟩
  have ex (i : Fin n) : ∃ K : Submodule R (U i), IsCoatom K := by
    let := nontriv i
    obtain ⟨K, hK, _⟩ :=
      (eq_top_or_exists_le_coatom (⊥ : Submodule R (U i))).resolve_left bot_ne_top
    exact ⟨K, hK⟩
  choose K hK using ex
  let q := LinearMap.piMap fun i => (K i).mkQ
  have hq : Function.Surjective q := fun y => by
    choose z hz using fun i => (K i).mkQ_surjective (y i)
    exact ⟨z, funext hz⟩
  let S (i : Fin n) := (U i) ⧸ K i
  have simple (i : Fin n) : IsSimpleModule R (S i) :=
    isSimpleModule_iff_isCoatom.mpr (hK i)
  let ψ := q.comp f
  have hψ : Ring.jacobson R ≤ LinearMap.ker ψ := by
    intro j hj
    apply LinearMap.mem_ker.mpr
    ext i
    change (K i).mkQ (j • b i) = 0
    rw [map_smul]
    exact Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator R (S i) hj) _
  let π := (Ring.jacobson R).liftQ ψ hψ
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨t, rfl⟩ := hq.comp hf y
    exact ⟨(Ring.jacobson R).mkQ t, rfl⟩
  have hle := Module.length_le_of_surjective π hπ
  have hlen : Module.length R (∀ i, S i) = n := by
    simp [Module.length_pi_of_fintype, Module.length_eq_one]
  rw [← hlen]
  exact hle

private theorem stable_critical [IsPrincipalIdealRing R] [IsNoetherian R M]
    (hfin : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤)
    {α : Ordinal.{u}} (hc : Critical α (⊥ : Submodule R M) ⊤) :
    StableMod (⊥ : Submodule R M) := by
  intro x
  by_contra! h
  simp only [Submodule.mem_bot] at h
  choose a ha j hj using h
  have hjge n : n ≤ j n := Nat.le_of_not_gt fun hlt => (hj n) (ha n _ hlt)
  let t : ℕ → ℕ := Nat.rec 0 fun _ k => j k + 1
  have hts : StrictMono t := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_succ_of_le (hjge (t i))
  have hs : ∀ n, ∃ a' : R, (∀ i < n, a' • x (j (t i)) = 0) ∧
      a' • x (j (t n)) ≠ 0 := by
    intro n
    exact ⟨a (t n), fun i hi => ha (t n) _ (by
      have hh := hts.monotone (Nat.succ_le_of_lt hi)
      change j (t i) + 1 ≤ t n at hh
      omega), hj (t n)⟩
  let n := (Module.length R (R ⧸ Ring.jacobson R)).toNat + 1
  have hb := axis_length_bound (R := R) (n := n) (fun i => x (j (t i)))
    (fun i => by
      obtain ⟨r, hr, hz⟩ := exists_axis_elements hc _ hs n i i.isLt
      exact ⟨r, hr, fun k hk => hz k k.isLt fun he => hk (Fin.ext he)⟩)
  have he := ENat.natCast_toNat hfin
  exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp (hb.trans_eq he.symm))

private theorem stable_of_pir [IsPrincipalIdealRing R] [IsNoetherian R M]
    (hfin : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤) (B : Submodule R M) :
    StableMod B := by
  classical
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    by_cases hB : B = ⊤
    · intro x
      exact ⟨0, fun r _ j => hB ▸ Submodule.mem_top⟩
    obtain ⟨V, hBV, α, hc⟩ := exists_critical B hB
    let K := B.comap V.subtype
    have ht := stable_critical (M := V ⧸ K) hfin (critical_quotient hBV.le hc)
    intro x
    obtain ⟨n, hn⟩ := ih V hBV x
    let I : Ideal R := ⨅ j : Fin n, V.comap (LinearMap.toSpanSingleton R M (x j))
    have hI (r : R) : r ∈ I ↔ ∀ j < n, r • x j ∈ V := by
      simp only [I, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
      exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.isLt⟩
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    have haI : a ∈ I := ha ▸ Ideal.mem_span_singleton_self a
    let y (j : ℕ) : V ⧸ K := K.mkQ ⟨a • x j, hn a ((hI a).mp haI) j⟩
    have hy (r : R) (j : ℕ) : r • y j ∈ (⊥ : Submodule R (V ⧸ K)) ↔
        (r * a) • x j ∈ B := by
      rw [Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change r • (a • x j) ∈ B ↔ (r * a) • x j ∈ B
      rw [mul_smul]
    obtain ⟨m, hm⟩ := ht y
    refine ⟨max m n, fun r hr j => ?_⟩
    have hrI : r ∈ I := (hI r).mpr fun i hi => hBV.le (hr i (hi.trans_le (le_max_right _ _)))
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (ha ▸ hrI)
    exact (hy s j).mp (hm s (fun i hi => (hy s i).mpr (hr i (hi.trans_le (le_max_left _ _)))) j)

end SemilocalPIRAnnihilators

/-- A left principal ideal ring with von Neumann regular top has ACC on right annihilators. -/
@[dart_ring_theorem]
theorem T_101608 {R : Type u} [Ring R] :
    P_66.left R ∧ P_31 R → P_89.right R := by
  rintro ⟨h66, h31⟩
  let : IsPrincipalIdealRing R := h66
  let : IsNoetherianRing R := (T_49.mp h66).1
  let : IsArtinianRing (R ⧸ Ring.jacobson R) := T_100072_left ⟨(T_49.mp h66).1, h31⟩
  let : IsArtinian R (R ⧸ Ring.jacobson R) := (GinnMoss.isArtinian_quotient_iff (Ring.jacobson R)).mpr inferInstance
  have hfin := Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr
    (show IsNoetherian R (R ⧸ Ring.jacobson R) ∧ IsArtinian R (R ⧸ Ring.jacobson R)
      from ⟨inferInstance, inferInstance⟩))
  exact CauchonFBN.P_89_right_of_stableMod (SemilocalPIRAnnihilators.stable_of_pir hfin ⊥)

/-- A right principal ideal ring with regular top has ACC on left annihilators. -/
theorem T_101608_mirror {R : Type u} [Ring R] :
    P_66.right R ∧ P_31 R → P_89.left R := fun ⟨h66, h31⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101608 (R := Rᵐᵒᵖ) ⟨h66, P_31.symmetric h31⟩)

end DartLean
