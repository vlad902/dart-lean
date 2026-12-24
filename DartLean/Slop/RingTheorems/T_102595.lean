module

public import DartLean.Slop.Injectivity.FIKernelExtension
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.RingProperties.P_149.Def

@[expose] public section

/-! # Countable semiperfect left FI-injective rings are left Ikeda–Nakayama

No published source for this rule is known; the proof is this project's own. Write `ℓ` and `r` for
left and right annihilators.

The main step (`exists_add_of_uniform`): if `R` is countable and left FI-injective, `Ry` is
uniform and `(A ∩ B)y = 0`, then `y ∈ r(A) + r(B)`. A semiperfect ring reduces to this case,
because `1` is a sum of local idempotents `e` and each `Re` is uniform (`uniform_mul`).

1. Enlarge `A` and then `B` to be maximal with `(A ∩ B)y = 0`, put `K = A ∩ B` and fix `u ∈ B`
   with `uy ≠ 0`. Call `X ⊇ K` good if `X ∩ B = K`. A good `X` is killed by some `c` with
   `uc = uy`; a maximal good `X` equals `ℓ(c)`, and then `Ruy` is essential in `Rc`
   (`exists_eq_ann`). So `A = ℓ(α)` and `B = ℓ(β)`.
2. Some finitely generated `F` with `F + K` good has a largest good `X ⊇ F + K`
   (`exists_largest`). Otherwise every good `F + K` has good extensions by `x₁` and by `x₂` with
   `x₁ + x₂ ∈ B ∖ K`, and no `c` with `Kc = 0`, `uc = uy` kills both. Running through the
   countably many `c ∈ R` gives an ascending chain whose good union is killed by no such `c`.
3. Let `X = ℓ(t)` be that ideal. If `Kδ = 0`, `uδ = uy` and `Ruδ` is essential in `Rδ`, then
   `δ ∈ tR + βR` (`exists_add_of_largest`). This applies to `δ = y` and to `δ = α`, and the second
   case gives `t ∈ αR + βR`.
-/

universe u

namespace DartLean

namespace CountableFIIN

variable {R : Type u} [Ring R]

/-- `Ry` is zero or uniform, elementwise. -/
def Uniform (y : R) : Prop :=
  ∀ a b : R, a * y ≠ 0 → b * y ≠ 0 → ∃ r s : R, r * (a * y) = s * (b * y) ∧ r * (a * y) ≠ 0

/-- Every nonzero element of `Rc` has a nonzero multiple in `Rv`. -/
def Ess (v c : R) : Prop :=
  ∀ a : R, a * c ≠ 0 → ∃ r s : R, r * (a * c) = s * v ∧ s * v ≠ 0

variable {K B X : Ideal R} {y u : R}

/-- A good ideal is killed by some `c` with `uc = uy`. -/
theorem exists_ann (hFI : P_108.left R) (hK : ∀ k ∈ K, k * y = 0) (hu : u ∈ B)
    (hX : X ⊓ B ≤ K) : ∃ c : R, (∀ x ∈ X, x * c = 0) ∧ u * c = u * y :=
  FIInjective.exists_mul_eq_and_mul_eq_zero hFI fun r hr => by
    rw [← mul_assoc]
    exact hK _ (hX ⟨hr, B.mul_mem_left r hu⟩)

theorem mem_of_mul_eq_zero (hy : Uniform y) (hB : ∀ b ∈ B, b * y = 0 → b ∈ K) (hu : u ∈ B)
    (huy : u * y ≠ 0) {c b : R} (hKc : ∀ k ∈ K, k * c = 0) (huc : u * c = u * y) (hb : b ∈ B)
    (hbc : b * c = 0) : b ∈ K := by
  by_contra hbK
  obtain ⟨r, s, hrs, hne⟩ := hy b u (fun h => hbK (hB b hb h)) huy
  have h := hKc (r * b - s * u) (hB _ (B.sub_mem (B.mul_mem_left r hb) (B.mul_mem_left s hu))
    (by rw [sub_mul, mul_assoc, mul_assoc, hrs, sub_self]))
  rw [sub_mul, mul_assoc, mul_assoc, hbc, huc, mul_zero, zero_sub, neg_eq_zero] at h
  exact hne (hrs.trans h)

/-- A maximal good ideal is the left annihilator of an element `c` with `Ruy` essential in `Rc`. -/
theorem exists_eq_ann (hFI : P_108.left R) (hy : Uniform y) (hK : ∀ k ∈ K, k * y = 0)
    (hB : ∀ b ∈ B, b * y = 0 → b ∈ K) (hu : u ∈ B) (huy : u * y ≠ 0) (hKX : K ≤ X)
    (hX : X ⊓ B ≤ K) (hmax : ∀ X' : Ideal R, X ≤ X' → X' ⊓ B ≤ K → X' ≤ X) :
    ∃ c : R, (∀ x, x * c = 0 ↔ x ∈ X) ∧ u * c = u * y ∧ Ess (u * y) c := by
  obtain ⟨c, hc, huc⟩ := exists_ann hFI hK hu hX
  have hle : LinearMap.ker (LinearMap.mulRight R c) ≤ X :=
    hmax _ (fun x hx => hc x hx) fun b hb =>
      mem_of_mul_eq_zero hy hB hu huy (fun k hk => hc k (hKX hk)) huc hb.2 hb.1
  refine ⟨c, fun x => ⟨fun h => hle h, hc x⟩, huc, fun a ha => ?_⟩
  have hnot : ¬ (X ⊔ Ideal.span {a}) ⊓ B ≤ K := fun h =>
    ha (hc a (hmax _ le_sup_left h (Submodule.mem_sup_right (Ideal.mem_span_singleton_self a))))
  obtain ⟨b, ⟨hbX, hb⟩, hbK⟩ := not_le_iff_exists_mem_notMem.mp hnot
  obtain ⟨x, hx, _, hz, rfl⟩ := Submodule.mem_sup.mp hbX
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨r', s, hrs, hne⟩ := hy _ u (fun h => hbK (hB _ hb h)) huy
  refine ⟨r' * r, s, ?_, hrs ▸ hne⟩
  have h := hc (r' * (x + r * a) - s * u) (hKX (hB _
    (B.sub_mem (B.mul_mem_left r' hb) (B.mul_mem_left s hu))
    (by rw [sub_mul, mul_assoc, mul_assoc, hrs, sub_self])))
  rw [sub_mul, mul_assoc, mul_assoc, huc, add_mul, hc x hx, zero_add, sub_eq_zero] at h
  rw [← h]
  simp only [mul_assoc]

/-- **The countability step.** Some finitely generated `F` has a largest good ideal above
`F + K`. -/
theorem exists_largest [Countable R] (hFI : P_108.left R) (hy : Uniform y)
    (hK : ∀ k ∈ K, k * y = 0) (hB : ∀ b ∈ B, b * y = 0 → b ∈ K) (hu : u ∈ B) (huy : u * y ≠ 0) :
    ∃ F X : Ideal R, F.FG ∧ F ⊔ K ≤ X ∧ X ⊓ B ≤ K ∧
      ∀ X' : Ideal R, F ⊔ K ≤ X' → X' ⊓ B ≤ K → X' ≤ X := by
  suffices h : ∃ F : Ideal R, F.FG ∧ (F ⊔ K) ⊓ B ≤ K ∧ ∀ x₁ x₂ : R,
      (F ⊔ K ⊔ Ideal.span {x₁}) ⊓ B ≤ K → (F ⊔ K ⊔ Ideal.span {x₂}) ⊓ B ≤ K →
        x₁ + x₂ ∈ B → x₁ + x₂ ∈ K by
    obtain ⟨F, hF, hFB, hadd⟩ := h
    have hmono {x x' : R} (hx : (F ⊔ K ⊔ Ideal.span {x}) ⊓ B ≤ K)
        (hx' : x' ∈ F ⊔ K ⊔ Ideal.span {x}) : (F ⊔ K ⊔ Ideal.span {x'}) ⊓ B ≤ K :=
      (inf_le_inf_right B (sup_le le_sup_left
        ((Ideal.span_singleton_le_iff_mem _).mpr hx'))).trans hx
    have hself (x : R) : x ∈ F ⊔ K ⊔ Ideal.span {x} :=
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)
    let X : Ideal R :=
      { carrier := {x | (F ⊔ K ⊔ Ideal.span {x}) ⊓ B ≤ K}
        zero_mem' := by simpa using hFB
        add_mem' := by
          rintro x₁ x₂ h₁ h₂ b ⟨hb, hbB⟩
          obtain ⟨f, hf, _, hz, rfl⟩ := Submodule.mem_sup.mp hb
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
          rw [mul_add, ← add_assoc] at hbB ⊢
          exact hadd _ _
            (hmono h₁ (add_mem (Submodule.mem_sup_left hf) (Ideal.mul_mem_left _ r (hself x₁))))
            (hmono h₂ (Ideal.mul_mem_left _ r (hself x₂))) hbB
        smul_mem' := fun r x hx => hmono hx (Ideal.mul_mem_left _ r (hself x)) }
    refine ⟨F, X, hF, fun x hx => ?_, fun x hx => hx.1 ⟨hself x, hx.2⟩, fun X' hFX hX' x hx => ?_⟩
    · exact (inf_le_inf_right B
        (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hx))).trans hFB
    · exact (inf_le_inf_right B
        (sup_le hFX ((Ideal.span_singleton_le_iff_mem _).mpr hx))).trans hX'
  by_contra! hno
  -- Every good `F` can be enlarged so as to exclude a given candidate `c`.
  have hstep (F : {F : Ideal R // F.FG ∧ (F ⊔ K) ⊓ B ≤ K}) (c : R) :
      ∃ F' : {F : Ideal R // F.FG ∧ (F ⊔ K) ⊓ B ≤ K}, F.val ≤ F'.val ∧
        ((∀ k ∈ K, k * c = 0) → u * c = u * y → ∃ x ∈ F'.val, x * c ≠ 0) := by
    obtain ⟨x₁, x₂, h₁, h₂, hxB, hxK⟩ := hno F.val F.property.1 F.property.2
    have hnew {x : R} (hx : (F.val ⊔ K ⊔ Ideal.span {x}) ⊓ B ≤ K) (hxc : x * c ≠ 0) :
        ∃ F' : {F : Ideal R // F.FG ∧ (F ⊔ K) ⊓ B ≤ K}, F.val ≤ F'.val ∧
          ((∀ k ∈ K, k * c = 0) → u * c = u * y → ∃ x ∈ F'.val, x * c ≠ 0) :=
      ⟨⟨F.val ⊔ Ideal.span {x}, Submodule.FG.sup F.property.1 (Submodule.fg_span_singleton x), by
        rwa [sup_right_comm]⟩, le_sup_left, fun _ _ =>
        ⟨x, Submodule.mem_sup_right (Ideal.mem_span_singleton_self x), hxc⟩⟩
    by_cases hc₁ : x₁ * c = 0
    · by_cases hc₂ : x₂ * c = 0
      · exact ⟨F, le_rfl, fun hKc huc => absurd (mem_of_mul_eq_zero hy hB hu huy hKc huc hxB
          (by rw [add_mul, hc₁, hc₂, add_zero])) hxK⟩
      · exact hnew h₂ hc₂
    · exact hnew h₁ hc₁
  choose next hle hkill using hstep
  obtain ⟨e, he⟩ := exists_surjective_nat R
  let F : ℕ → {F : Ideal R // F.FG ∧ (F ⊔ K) ⊓ B ≤ K} := fun n =>
    Nat.rec ⟨⊥, Submodule.fg_bot, by simp⟩ (fun n F => next F (e n)) n
  have hmono : Monotone fun n => (F n).val ⊔ K :=
    monotone_nat_of_le_succ fun n => sup_le_sup_right (hle (F n) (e n)) K
  obtain ⟨c, hc, huc⟩ := exists_ann (X := ⨆ n, (F n).val ⊔ K) hFI hK hu fun x hx => by
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hx.1
    exact (F n).property.2 ⟨hn, hx.2⟩
  obtain ⟨n, rfl⟩ := he c
  obtain ⟨x, hx, hxc⟩ := hkill (F n) (e n)
    (fun k hk => hc k (Submodule.mem_iSup_of_mem 0 (Submodule.mem_sup_right hk))) huc
  exact hxc (hc x (Submodule.mem_iSup_of_mem (n + 1) (Submodule.mem_sup_left hx)))

/-- **Approximation over a largest good ideal.** -/
theorem exists_add_of_largest (hFI : P_108.left R) (hK : ∀ k ∈ K, k * y = 0) (hKB : K ≤ B)
    (hB : ∀ b ∈ B, b * y = 0 → b ∈ K) (hu : u ∈ B) {F : Ideal R} (hF : F.FG) (hFX : F ⊔ K ≤ X)
    (hX : X ⊓ B ≤ K) (hmax : ∀ X' : Ideal R, F ⊔ K ≤ X' → X' ⊓ B ≤ K → X' ≤ X) {t β δ : R}
    (ht : ∀ x, x * t = 0 ↔ x ∈ X) (hut : u * t = u * y) (hβ : ∀ x, x * β = 0 ↔ x ∈ B)
    (hKδ : ∀ k ∈ K, k * δ = 0) (huδ : u * δ = u * y) (hδ : Ess (u * y) δ) :
    ∃ a b : R, δ = t * a + β * b := by
  have hKt (k : R) (hk : k ∈ K) : k * t = 0 := (ht k).mpr (hFX (Submodule.mem_sup_right hk))
  have hKβ (k : R) (hk : k ∈ K) : k * β = 0 := (hβ k).mpr (hKB hk)
  have huβ : u * β = 0 := (hβ u).mpr hu
  let G : Ideal R := F ⊔ Ideal.span {u}
  have hG : G.FG := Submodule.FG.sup hF (Submodule.fg_span_singleton u)
  obtain ⟨q, hq⟩ := FIInjective.exists_mul_eq_of_ker_le hFI
    (LinearMap.mulRight R β ∘ₗ G.subtype) (LinearMap.mulRight R (δ - t) ∘ₗ G.subtype)
    (by
      rintro ⟨g, hg⟩ hgβ
      have hgB : g ∈ B := (hβ g).mp hgβ
      obtain ⟨f, hf, _, hz, rfl⟩ := Submodule.mem_sup.mp hg
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hfK : f ∈ K := hX ⟨hFX (Submodule.mem_sup_left hf),
        by simpa using B.sub_mem hgB (B.mul_mem_left r hu)⟩
      change (f + r * u) * (δ - t) = 0
      rw [add_mul, mul_sub, hKδ f hfK, hKt f hfK, mul_assoc, mul_sub, huδ, hut]
      simp)
    (by rw [LinearMap.range_comp, Submodule.range_subtype]; exact Submodule.FG.map _ hG)
  have hq (g : R) (hg : g ∈ G) : g * (δ - t) = g * β * q := hq ⟨g, hg⟩
  let w : R := δ - t - β * q
  have hFw (f : R) (hf : f ∈ F) : f * w = 0 := by
    simp only [w]
    rw [mul_sub, hq f (Submodule.mem_sup_left hf), mul_assoc, sub_self]
  have huw : u * w = 0 := by
    simp only [w]
    rw [mul_sub, mul_sub, huδ, hut, ← mul_assoc, huβ, zero_mul, sub_self, sub_self]
  have hKw (k : R) (hk : k ∈ K) : k * w = 0 := by
    simp only [w]
    rw [mul_sub, mul_sub, hKδ k hk, hKt k hk, ← mul_assoc, hKβ k hk, zero_mul, sub_self, sub_self]
  -- `Xw ∩ Ruy = 0`, since `X` is the largest good ideal.
  let X' : Ideal R :=
    { carrier := {z | ∃ r : R, z + r * u ∈ X ∧ z * w = r * (u * y)}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro z z' ⟨r, h₁, h₂⟩ ⟨r', h₁', h₂'⟩
        refine ⟨r + r', ?_, by rw [add_mul, h₂, h₂', add_mul]⟩
        rw [add_mul, add_add_add_comm]
        exact X.add_mem h₁ h₁'
      smul_mem' := by
        rintro s z ⟨r, h₁, h₂⟩
        refine ⟨s * r, ?_, by rw [smul_eq_mul, mul_assoc, h₂, mul_assoc]⟩
        rw [smul_eq_mul, mul_assoc, ← mul_add]
        exact X.mul_mem_left s h₁ }
  have hX' : X' ≤ X := by
    refine hmax X' (sup_le (fun f hf => ⟨0, ?_, ?_⟩) fun k hk => ⟨0, ?_, ?_⟩) ?_
    · simpa using hFX (Submodule.mem_sup_left hf)
    · rw [hFw f hf, zero_mul]
    · simpa using hFX (Submodule.mem_sup_right hk)
    · rw [hKw k hk, zero_mul]
    · rintro z ⟨⟨r, h₁, h₂⟩, hzB⟩
      have hzr : z + r * u ∈ K := hX ⟨h₁, B.add_mem hzB (B.mul_mem_left r hu)⟩
      have hzw := hKw _ hzr
      rw [add_mul, mul_assoc r, huw, mul_zero, add_zero, h₂, ← mul_assoc] at hzw
      simpa using K.sub_mem hzr (hB _ (B.mul_mem_left r hu) hzw)
  have hdisj (x r : R) (hx : x ∈ X) (hxr : x * w = r * (u * y)) : r * (u * y) = 0 := by
    have hz : x - r * u ∈ X := hX' ⟨r, by simpa using hx, by
      rw [sub_mul, mul_assoc r, huw, mul_zero, sub_zero, hxr]⟩
    rw [← mul_assoc]
    exact hK _ (hX ⟨by simpa using X.sub_mem hx hz, B.mul_mem_left r hu⟩)
  obtain ⟨e, he, hδe⟩ := FIInjective.exists_mul_of_disjoint hFI
    (K := Submodule.map (LinearMap.mulRight R w) X) (L := Ideal.span {δ})
    (by
      rw [Submodule.disjoint_def]
      rintro _ ⟨x, hx, rfl⟩ hz
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz
      change x * w = 0
      by_contra hne
      have ha : a * δ = x * w := ha
      obtain ⟨r, s, hrs, hs⟩ := hδ a (ha ▸ hne)
      exact hs (hdisj (r * x) s (X.mul_mem_left r hx) (by rw [mul_assoc, ← ha, hrs])))
    (Submodule.fg_span_singleton δ)
  have hδe := hδe δ (Ideal.mem_span_singleton_self δ)
  obtain ⟨a, ha⟩ := (P_95_iff R).mp (T_160 hFI) t (δ - β * (q * e)) fun x hx => by
    have hxX := (ht x).mp hx
    have h : x * w * e = 0 := he _ (⟨x, hxX, rfl⟩)
    have hw : x * w = x * δ - x * β * q := by
      simp only [w]
      rw [mul_sub, mul_sub, hx, sub_zero, mul_assoc]
    rw [hw, sub_mul, mul_assoc x δ, hδe] at h
    rw [mul_sub, ← h]
    simp only [mul_assoc]
  exact ⟨a, q * e, by rw [← ha, sub_add_cancel]⟩

/-- Enlarge `A` to be maximal with `(A ∩ B)y = 0`. -/
theorem exists_maximal {A : Ideal R} (h : ∀ x ∈ A ⊓ B, x * y = 0) :
    ∃ A' : Ideal R, A ≤ A' ∧ (∀ x ∈ A' ⊓ B, x * y = 0) ∧
      ∀ X : Ideal R, A' ≤ X → (∀ x ∈ X ⊓ B, x * y = 0) → X ≤ A' := by
  obtain ⟨M, hAM, hM⟩ := zorn_le_nonempty₀ {X : Ideal R | ∀ x ∈ X ⊓ B, x * y = 0}
    (fun c hc hchain X₀ hX₀ => ⟨sSup c, fun x hx => by
      obtain ⟨X, hX, hxX⟩ := (Submodule.mem_sSup_of_directed ⟨X₀, hX₀⟩ hchain.directedOn).mp hx.1
      exact hc hX x ⟨hxX, hx.2⟩, fun X hX => le_sSup hX⟩) A h
  exact ⟨M, hAM, hM.prop, fun X hMX hX => hM.le_of_ge hX hMX⟩

theorem mem_of_maximal {A : Ideal R} (h : ∀ x ∈ A ⊓ B, x * y = 0)
    (hmax : ∀ X : Ideal R, A ≤ X → (∀ x ∈ X ⊓ B, x * y = 0) → X ≤ A) {b : R} (hb : b ∈ B)
    (hby : b * y = 0) : b ∈ A ⊓ B := by
  refine ⟨hmax (A ⊔ Ideal.span {b}) le_sup_left ?_
    (Submodule.mem_sup_right (Ideal.mem_span_singleton_self b)), hb⟩
  rintro _ ⟨hx, hxB⟩
  obtain ⟨a, ha, _, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [add_mul, mul_assoc, hby, mul_zero, add_zero]
  exact h a ⟨ha, by simpa using B.sub_mem hxB (B.mul_mem_left r hb)⟩

/-- **Ikeda–Nakayama for uniform `Ry`** in a countable left FI-injective ring. -/
theorem exists_add_of_uniform [Countable R] (hFI : P_108.left R) (hy : Uniform y) {A B : Ideal R}
    (h : ∀ x ∈ A ⊓ B, x * y = 0) :
    ∃ b c : R, (∀ x ∈ A, x * b = 0) ∧ (∀ x ∈ B, x * c = 0) ∧ y = b + c := by
  obtain ⟨A₁, hA, hA₁, hAmax⟩ := exists_maximal h
  obtain ⟨B₁, hBB, hB₁, hBmax⟩ := exists_maximal (A := B) (B := A₁) (y := y)
    (by rwa [inf_comm])
  have hAB : ∀ x ∈ A₁ ⊓ B₁, x * y = 0 := by rwa [inf_comm]
  have hAmax' (X : Ideal R) (hX : A₁ ≤ X) (hXB : ∀ x ∈ X ⊓ B₁, x * y = 0) : X ≤ A₁ :=
    hAmax X hX fun x hx => hXB x ⟨hx.1, hBB hx.2⟩
  suffices H : ∃ b c : R, (∀ x ∈ A₁, x * b = 0) ∧ (∀ x ∈ B₁, x * c = 0) ∧ y = b + c by
    obtain ⟨b, c, hb, hc, hbc⟩ := H
    exact ⟨b, c, fun x hx => hb x (hA hx), fun x hx => hc x (hBB hx), hbc⟩
  by_cases hB0 : ∀ b ∈ B₁, b * y = 0
  · exact ⟨0, y, by simp, hB0, by simp⟩
  by_cases hA0 : ∀ a ∈ A₁, a * y = 0
  · exact ⟨y, 0, hA0, by simp, by simp⟩
  push Not at hB0 hA0
  obtain ⟨u, hu, huy⟩ := hB0
  obtain ⟨u', hu', huy'⟩ := hA0
  have hBK (b : R) (hb : b ∈ B₁) (hby : b * y = 0) : b ∈ A₁ ⊓ B₁ :=
    mem_of_maximal hAB hAmax' hb hby
  have hAK (a : R) (ha : a ∈ A₁) (hay : a * y = 0) : a ∈ A₁ ⊓ B₁ :=
    (mem_of_maximal hB₁ hBmax ha hay).symm
  obtain ⟨α, hα, huα, hαess⟩ := exists_eq_ann hFI hy hAB hBK hu huy inf_le_left le_rfl
    fun X hX hXB => hAmax' X hX fun x hx => hAB x (hXB hx)
  obtain ⟨β, hβ, -, -⟩ := exists_eq_ann hFI hy hAB hAK hu' huy' inf_le_right (inf_comm _ _).le
    fun X hX hXA => hBmax X hX fun x hx => hAB x (hXA hx)
  obtain ⟨F, X, hF, hFX, hXB, hXmax⟩ := exists_largest hFI hy hAB hBK hu huy
  obtain ⟨t, ht, hut, htess⟩ := exists_eq_ann hFI hy hAB hBK hu huy (le_sup_right.trans hFX) hXB
    fun X' hXX' hX' => hXmax X' (hFX.trans hXX') hX'
  have key {δ : R} := exists_add_of_largest (δ := δ) hFI hAB inf_le_right hBK hu hF hFX hXB hXmax
    ht hut hβ
  obtain ⟨a, b, hab⟩ := key (fun k hk => (hα k).mpr hk.1) huα hαess
  obtain ⟨a', b', hab'⟩ := key hAB rfl fun z hz => by
    obtain ⟨r, s, hrs, hne⟩ := hy z u hz huy
    exact ⟨r, s, hrs, hrs ▸ hne⟩
  -- `α = ta + βb` gives `ℓ(ta) = ℓ(t)`, hence `t ∈ taR`.
  have huta : u * (t * a) = u * y := by
    rw [← huα, hab, mul_add, ← mul_assoc u β, (hβ u).mpr hu, zero_mul, add_zero]
  obtain ⟨d, hd⟩ := (P_95_iff R).mp (T_160 hFI) (t * a) t fun r hr => by
    by_contra hne
    obtain ⟨p, s, hps, hs⟩ := htess r hne
    apply hs
    rw [← huta, ← mul_assoc u, hut, ← mul_assoc, ← hps]
    simp only [mul_assoc, hr, mul_zero]
  have hta : t * a = α - β * b := by rw [hab, add_sub_cancel_right]
  refine ⟨α * (d * a'), β * (b' - b * (d * a')), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [← mul_assoc, (hα x).mpr hx, zero_mul]
  · rw [← mul_assoc, (hβ x).mpr hx, zero_mul]
  · rw [hta] at hd
    conv_lhs => rw [hab', hd]
    noncomm_ring

/-- In a left FI-injective ring `Rye` is zero or uniform for a local idempotent `e`. -/
theorem uniform_mul (hFI : P_108.left R) {e : R} (he : IsLocalIdempotent e) (y : R) :
    Uniform (y * e) := by
  intro a b ha hb
  by_contra! hno
  have hee : e * e = e := he.isIdempotentElem
  obtain ⟨c, hc, hac⟩ := FIInjective.exists_mul_of_disjoint hFI
    (K := Ideal.span {b * (y * e)}) (L := Ideal.span {a * (y * e)})
    (by
      rw [Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz'
      rw [← hr]
      exact hno r s hr)
    (Submodule.fg_span_singleton _)
  have hc := hc _ (Ideal.mem_span_singleton_self _)
  have hac := hac _ (Ideal.mem_span_singleton_self _)
  set x := a * (y * e) with hx
  set z := b * (y * e) with hz
  have hxe : x * e = x := by rw [hx, mul_assoc, mul_assoc, hee]
  have hze : z * e = z := by rw [hz, mul_assoc, mul_assoc, hee]
  have hxd : x * (e * c * e) = x := by rw [← mul_assoc, ← mul_assoc, hxe, hac, hxe]
  have hzd : z * (e * c * e) = 0 := by rw [← mul_assoc, ← mul_assoc, hze, hc, zero_mul]
  rcases he.mem_jacobson_or_isUnit (e * c * e) (by simp only [← mul_assoc, hee])
    (by rw [mul_assoc, hee]) with hJ | ⟨d, -, -, hd, -⟩
  · have hu : IsUnit (1 - e * c * e) := by
      simpa [sub_eq_add_neg] using mem_jacobson_iff_isUnit.mp hJ (-1) 1
    exact ha (hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hxd, sub_self]))
  · exact hb (by rw [← hze, ← hd, ← mul_assoc, hzd, zero_mul])

end CountableFIIN

@[dart_ring_theorem]
theorem T_102595 {R : Type u} [Ring R] : P_149 R ∧ P_25 R ∧ P_108.left R → P_106.left R := by
  rintro ⟨h149, h25, h108⟩
  have : Countable R := h149
  intro A B y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨n, ε, hε, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
    choose b c hb hc hbc using fun i => CountableFIIN.exists_add_of_uniform h108
      (CountableFIIN.uniform_mul h108 (hloc i) y) (A := A) (B := B)
      (fun x hx => by rw [← mul_assoc, hy x hx, zero_mul])
    refine ⟨∑ i, b i, ∑ i, c i, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [Finset.mul_sum, Finset.sum_eq_zero fun i _ => hb i x hx]
    · rw [Finset.mul_sum, Finset.sum_eq_zero fun i _ => hc i x hx]
    · rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun i _ => hbc i, ← Finset.mul_sum,
        hε.complete, mul_one]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- The opposite-ring mirror of `T_102595`. -/
theorem T_102595_mirror {R : Type u} [Ring R] :
    P_149 R ∧ P_25 R ∧ P_108.right R → P_106.right R := fun ⟨h149, h25, h108⟩ =>
  T_102595 ⟨P_149.symmetric h149, P_25.symmetric h25, h108⟩

end DartLean
