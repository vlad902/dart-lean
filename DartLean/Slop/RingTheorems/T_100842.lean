module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingTheorems.T_61
public import DartLean.Slop.RingTheorems.T_62
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # `T_100842` — Baer ∧ FI-injective ⟹ continuous ∧ Ikeda–Nakayama

**Proof** (left-handed; `R` Baer, left FI-injective, so a left-linear `f : T → R` with finitely
generated image is right multiplication by some `c`).
1. *Left CS.*  For a left ideal `N`, `D = l(r(N))` is a summand (Baer) and contains `N`.  If
   `0 ≠ x ∈ D` with `Rx ∩ N = 0`, FI on `N ⊕ Rx → Rx` gives `c` with `N c = 0`, `x c = x`; but
   `c ∈ r(N)` and `x ∈ l(r(N))`, so `x = x c = 0`.  So `N` is essential in `D`.
2. *C2.*  Left FI ⟹ left P-injective (`T_160`) ⟹ C2 (`isC2Ring_of_P_95_left`).
3. *HN for a finitely generated `P`* (`exists_mul_of_inf`).  If `(T ∩ P) y = 0`, then
   `t + p ↦ p y` is a well-defined left-linear map on `T + P` with finitely generated image `P y`,
   hence right multiplication by some `c`: `T c = 0`, `p c = p y` on `P`.
4. *Left IN.*  For left ideals `A`, `B` put `D_A = l(r(A)) = Re`, `D_B = l(r(B)) = Rf`; by step 1,
   `A ∩ B` is essential in `D_A ∩ D_B`.  `R` is left nonsingular (Baer ⟹ Rickart ⟹ nonsingular,
   `T_62`, `T_61`), so `(A ∩ B) a = 0` forces `(D_A ∩ D_B) a = 0`.  Step 3 with `T = D_A`,
   `P = D_B = Rf` gives `c` with `D_A c = 0` and `D_B (a - c) = 0`; hence `A c = 0`,
   `B (a - c) = 0`.

The Baer hypothesis cannot be weakened to nonsingularity: left nonsingular ∧ left FI does not even
give left CS.  Citation: none; the proof is elementary.
-/

namespace BaerFI

variable {R : Type u} [Ring R]

/-- **Huynh's HN condition for a finitely generated left ideal**, in a left FI-injective ring: if
`(T ∩ P) y = 0` with `P` finitely generated, then `y = c + (y - c)` with `T c = 0` and
`P (y - c) = 0`. -/
theorem exists_mul_of_inf (h : P_108.left R) {T P : Ideal R} (hP : P.FG) {y : R}
    (hy : ∀ x ∈ T ⊓ P, x * y = 0) :
    ∃ c : R, (∀ t ∈ T, t * c = 0) ∧ ∀ p ∈ P, p * c = p * y := by
  let f0 : R →ₗ.[R] R := ⟨T, 0⟩
  let f1 : R →ₗ.[R] R := ⟨P, (LinearMap.toSpanSingleton R R y).comp P.subtype⟩
  have H : ∀ (x : f0.domain) (z : f1.domain), (x : R) = z → f0 x = f1 z := by
    intro x z hxz
    have hx : (x : R) ∈ T := x.property
    have hz : (z : R) ∈ P := z.property
    change (0 : R) = (z : R) • y
    rw [hxz] at hx
    exact (hy _ ⟨hx, hz⟩).symm
  let F := f0.sup f1 H
  have hval : ∀ (t p : R) (ht : t ∈ T) (hp : p ∈ P) (z : F.domain), t + p = z →
      F z = p * y := by
    intro t p ht hp z hz
    refine (LinearPMap.sup_apply H ⟨t, ht⟩ ⟨p, hp⟩ z hz).trans ?_
    change (0 : R) + p • y = p * y
    rw [zero_add, smul_eq_mul]
  have hrange : LinearMap.range F.toFun = Submodule.map (LinearMap.toSpanSingleton R R y) P := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, ht, p, hp, hz⟩ := Submodule.mem_sup.mp z.property
      rw [LinearPMap.toFun_eq_coe, hval t p ht hp z hz]
      exact Submodule.mem_map.mpr ⟨p, hp, by simp⟩
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hw
      have hz : p ∈ F.domain := Submodule.mem_sup_right hp
      refine ⟨⟨p, hz⟩, ?_⟩
      rw [LinearPMap.toFun_eq_coe, hval 0 p T.zero_mem hp _ (zero_add p)]
      simp
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul F.toFun).mp
    (h F.domain F.toFun (hrange ▸ Submodule.FG.map (LinearMap.toSpanSingleton R R y) hP))
  refine ⟨c, fun t ht => ?_, fun p hp => ?_⟩
  · have hz : t ∈ F.domain := Submodule.mem_sup_left ht
    rw [← hc t hz, LinearPMap.toFun_eq_coe, hval t 0 ht P.zero_mem _ (add_zero t), zero_mul]
  · have hz : p ∈ F.domain := Submodule.mem_sup_right hp
    rw [← hc p hz, LinearPMap.toFun_eq_coe, hval 0 p T.zero_mem hp _ (zero_add p)]

/-- The **closure** `l(r(N))` of a left ideal: a direct summand in a Baer ring. -/
abbrev closure (N : Ideal R) : Ideal R := leftAnnihilator (rightAnnihilator (N : Set R) : Set R)

/-- In a left FI-injective ring, every left ideal `N` is essential in `l(r(N))`. -/
theorem isEssentialIn_closure (h : P_108.left R) (N : Ideal R) :
    IsEssentialIn N (closure N) := by
  refine ⟨fun x hx => subset_leftAnnihilator_rightAnnihilator (N : Set R) hx,
    fun K hK hK0 hcon => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hdisj : Disjoint N (Ideal.span {x}) := by
    rw [disjoint_iff, eq_bot_iff, ← hcon]
    exact inf_le_inf_left N ((Ideal.span_singleton_le_iff_mem _).mpr hxK)
  obtain ⟨c, hcN, hcx⟩ :=
    FIInjective.exists_mul_of_disjoint h hdisj (Submodule.fg_span_singleton x)
  have hcr : c ∈ rightAnnihilator (N : Set R) := fun n hn => hcN n hn
  have h0 : x * c = 0 := hK hxK c hcr
  exact hx0 (by rw [← hcx x (Ideal.mem_span_singleton_self x), h0])

/-- **Baer ∧ left FI ⟹ left CS.** -/
theorem isCSRing (h7 : P_7 R) (h : P_108.left R) : IsCSRing R :=
  fun N => ⟨closure N, h7 _, isEssentialIn_closure h N⟩

/-- Essential submodules intersect to an essential submodule of the intersection. -/
theorem isEssentialIn_inf {A B E F : Ideal R} (hA : IsEssentialIn A E) (hB : IsEssentialIn B F) :
    IsEssentialIn (A ⊓ B) (E ⊓ F) := by
  refine ⟨inf_le_inf hA.le hB.le, fun K hK hK0 hcon => ?_⟩
  have h1 : A ⊓ K ≠ ⊥ := hA.2 K (hK.trans inf_le_left) hK0
  have h2 : B ⊓ (A ⊓ K) ≠ ⊥ := hB.2 _ (inf_le_right.trans (hK.trans inf_le_right)) h1
  refine h2 (le_bot_iff.mp ?_)
  rw [← hcon]
  exact le_inf (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    (inf_le_right.trans inf_le_right)

/-- **Baer ∧ left FI ⟹ left Ikeda–Nakayama.** -/
theorem P_106_left (h7 : P_7 R) (h : P_108.left R) : P_106.left R := by
  have hns : IsLeftNonsingular R := T_61 (T_62 h7).1
  intro A B a
  refine ⟨fun ha => ?_, ?_⟩
  · have hess := isEssentialIn_inf (isEssentialIn_closure h A) (isEssentialIn_closure h B)
    -- `(l r A ∩ l r B) a = 0`, by nonsingularity.
    have hDa : ∀ x ∈ closure A ⊓ closure B, x * a = 0 := by
      intro x hx
      refine hns (x * a) (isEssential_of_forall_exists_mul fun k hk0 => ?_)
      by_cases hkx : k * x = 0
      · exact ⟨1, by rwa [one_mul], by
          rw [one_mul, mem_leftAnnihilator_singleton, ← mul_assoc, hkx, zero_mul]⟩
      · have hkxD : k * x ∈ closure A ⊓ closure B := Submodule.smul_mem _ k hx
        obtain ⟨r, hr0, hrAB⟩ := exists_smul_mem_of_isEssentialIn hess hkxD hkx
        rw [smul_eq_mul] at hr0 hrAB
        refine ⟨r, fun hrk => hr0 (by rw [← mul_assoc, hrk, zero_mul]), ?_⟩
        rw [mem_leftAnnihilator_singleton, ← mul_assoc, mul_assoc r k x]
        exact ha _ hrAB
    -- `closure B = R f` is finitely generated.
    obtain ⟨f, -, hf⟩ := P_7_left_iff_exists_isIdempotentElem.mp h7
      (rightAnnihilator (B : Set R) : Set R)
    have hfg : (closure B).FG := by
      rw [show closure B = Ideal.span {f} from hf]
      exact Submodule.fg_span_singleton f
    obtain ⟨c, hcA, hcB⟩ := exists_mul_of_inf h hfg hDa
    refine ⟨c, a - c, fun x hx => hcA x ((isEssentialIn_closure h A).le hx), fun x hx => ?_,
      by abel⟩
    rw [mul_sub, hcB x ((isEssentialIn_closure h B).le hx), sub_self]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

end BaerFI

variable {R : Type u} [Ring R]

/-- **T_100842, left-handed version** (side codes `0:7 ∧ 2:108 ⟹ 2:92 ∧ 2:106`). -/
theorem T_100842_left : P_7 R ∧ P_108.left R → P_92.left R ∧ P_106.left R :=
  fun ⟨h7, h⟩ => ⟨⟨BaerFI.isCSRing h7 h, isC2Ring_of_P_95_left (T_160 h)⟩,
    BaerFI.P_106_left h7 h⟩

/-- **T_100842** (matching `T_100842/LOG.yaml`, side codes `0:7 ∧ 3:108 ⟹ 3:92 ∧ 3:106`):
*Baer ∧ right FI-injective ⟹ right continuous ∧ right Ikeda–Nakayama.* -/
@[dart_ring_theorem]
theorem T_100842 : P_7 R ∧ P_108.right R → P_92.right R ∧ P_106.right R :=
  fun ⟨h7, h⟩ => T_100842_left (R := Rᵐᵒᵖ) ⟨P_7.symmetric h7, h⟩

end DartLean
