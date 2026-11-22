module

public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The centre of a left semi-Artinian ring is semi-Artinian

`P_177.left R` says every proper left ideal of `R` has a cover. This file proves that the centre
`Z = Z(R)` then has the same property (`SemiArtinianCenter.center`), which is `MP_10_P_177`.

1. **Central elements are π-regular with a central weak inverse**
   (`exists_pow_eq_pow_succ_mul`, `exists_pow_weakInverse`). Fix a central `z` and let `N` be the
   `z`-power torsion of `R`. Among left ideals `I ⊇ N` on which `z` is surjective modulo `N`, take
   a maximal one by Zorn. If it were proper, a cover `M ⋗ I` would contain some `m ∉ I`. Then
   `zm ∉ I`, because `z` is injective modulo `N`, so `M = I + R·zm`. That makes `z` surjective on
   `M` modulo `N`, which contradicts maximality. So `I = R`, and `1 ≡ z b (mod N)` gives
   `zᵏ = zᵏ⁺¹ b`. `Center.exists_central_weakInverse` then makes the weak inverse of `zᵏ⁺¹`
   central.
2. **Covers in `Z`.** Given a proper ideal `𝔫` of `Z`, Zorn gives a left ideal `L₀` of `R`
   maximal with `L₀ ∩ Z ⊆ 𝔫`, and a cover `M ⋗ L₀`. By maximality, `M` contains some central
   `z ∉ 𝔫`. The colon ideal `(𝔫 : z)` is maximal. If `wz ∉ 𝔫`, then `w` acts nontrivially on the
   simple module `M/L₀`, hence injectively. Step 1 gives `t = wᵏ⁺¹ = t v t` with `v` central, so
   `t (1 - vt) z = 0` forces `(1 - vt) z ∈ L₀ ∩ Z ⊆ 𝔫`. Hence `𝔫 + Zz` covers `𝔫`.

This route needs neither the T-nilpotence of `nil(Z)` nor the superatomicity of the Boolean
algebra of central idempotents. Those are the other two ingredients of the Năstăsescu–Popescu
characterization of commutative semi-Artinian rings (C. Năstăsescu and N. Popescu,
*Anneaux semi-artiniens*, Bull. Soc. Math. France **96** (1968) 357–368), and the direct
argument does not need it.
-/

universe u

namespace DartLean

namespace SemiArtinianCenter

variable {R : Type u} [Ring R]

/-- The `z`-power torsion `{r | ∃ n, zⁿ r = 0}` of a central `z`, as a left ideal. -/
def powTorsion {z : R} (hz : ∀ a : R, z * a = a * z) : Ideal R where
  carrier := {r | ∃ n : ℕ, z ^ n * r = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_add, pow_add, mul_assoc, mul_assoc, hn, mul_zero, add_zero, ← mul_assoc,
      (Commute.pow_pow_self z m n).eq, mul_assoc, hm, mul_zero]
  smul_mem' := by
    rintro c a ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, ((Commute.pow_left (hz c) n)).eq, mul_assoc, hn, mul_zero]

theorem mem_powTorsion {z : R} (hz : ∀ a : R, z * a = a * z) {r : R} :
    r ∈ powTorsion hz ↔ ∃ n : ℕ, z ^ n * r = 0 := Iff.rfl

/-- In a left semi-Artinian ring, every central `z` satisfies `zᵏ = zᵏ⁺¹ b` for some `k`, `b`. -/
theorem exists_pow_eq_pow_succ_mul (hsa : P_177.left R) {z : R}
    (hz : ∀ a : R, z * a = a * z) : ∃ (k : ℕ) (b : R), z ^ k = z ^ (k + 1) * b := by
  set N := powTorsion hz with hN
  -- `z` is injective modulo `N`.
  have hinj : ∀ b : R, z * b ∈ N → b ∈ N := by
    rintro b ⟨n, hn⟩
    exact ⟨n + 1, by rw [pow_succ, mul_assoc, hn]⟩
  set S : Set (Ideal R) := {I | N ≤ I ∧ ∀ a ∈ I, ∃ b ∈ I, a - z * b ∈ N} with hS
  have hNS : N ∈ S := ⟨le_rfl, fun a ha => ⟨0, N.zero_mem, by simpa using ha⟩⟩
  obtain ⟨I, -, hImax⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hchain y hy
    refine ⟨sSup c, ⟨le_trans (hcS hy).1 (le_sSup hy), fun a ha => ?_⟩, fun w hw => le_sSup hw⟩
    obtain ⟨x, hxc, hax⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp ha
    obtain ⟨b, hb, hab⟩ := (hcS hxc).2 a hax
    exact ⟨b, le_sSup hxc hb, hab⟩) N hNS
  obtain ⟨hNI, hIsurj⟩ := hImax.prop
  by_cases hItop : I = ⊤
  · obtain ⟨b, -, hb⟩ := hIsurj 1 (hItop ▸ Submodule.mem_top)
    obtain ⟨n, hn⟩ := hb
    refine ⟨n, b, ?_⟩
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ] at hn
    exact sub_eq_zero.mp hn
  exfalso
  obtain ⟨M, hIM, hMI, hmin⟩ := hsa I hItop
  obtain ⟨m, hmM, hmI⟩ : ∃ m ∈ M, m ∉ I := by
    by_contra hc
    push Not at hc
    exact hMI (le_antisymm hc hIM)
  -- `z m ∉ I`
  have hzm : z * m ∉ I := by
    intro h
    obtain ⟨b, hb, hzb⟩ := hIsurj _ h
    have : m - b ∈ N := hinj _ (by rwa [mul_sub])
    exact hmI (by simpa using I.add_mem (hNI this) hb)
  have hle : I ⊔ Ideal.span {z * m} ≤ M :=
    sup_le hIM (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (M.mul_mem_left z hmM)))
  have hMeq : I ⊔ Ideal.span {z * m} = M := by
    rcases hmin _ le_sup_left hle with h | h
    · exact absurd (h ▸ (le_sup_right : Ideal.span {z * m} ≤ _) (Ideal.subset_span rfl)) hzm
    · exact h
  have hMS : M ∈ S := by
    refine ⟨le_trans hNI hIM, fun a ha => ?_⟩
    rw [← hMeq] at ha
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, hb, hib⟩ := hIsurj i hi
    refine ⟨b + s * m, M.add_mem (hIM hb) (M.mul_mem_left s hmM), ?_⟩
    have : i + s • (z * m) - z * (b + s * m) = i - z * b := by
      rw [smul_eq_mul, mul_add, ← mul_assoc z s, hz s]; noncomm_ring
    rw [this]; exact hib
  exact hMI (le_antisymm (hImax.2 hMS hIM) hIM)

/-- **Central elements of a left semi-Artinian ring are π-regular, with a central weak
inverse.** -/
theorem exists_pow_weakInverse (hsa : P_177.left R) {d : R} (hd : ∀ a : R, d * a = a * d) :
    ∃ (k : ℕ) (v : Subring.center R), d ^ (k + 1) = d ^ (k + 1) * v * d ^ (k + 1) := by
  obtain ⟨k, x, hk'⟩ := exists_pow_eq_pow_succ_mul hsa hd
  have hk : d ^ k = x * d ^ (k + 1) := by rw [hk']; exact ((Commute.pow_left (hd x) _)).eq
  have hdx : ∀ n : ℕ, d ^ n * x = x * d ^ n := fun n => ((Commute.pow_left (hd x) n)).eq
  have hm : d ^ (k + 1) = x * d ^ (k + 1 + 1) := by
    rw [pow_succ, hk, mul_assoc, ← pow_succ]
  have key : ∀ n : ℕ, d ^ (k + 1) = x ^ n * d ^ (n + (k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, pow_add, hm, ← mul_assoc (d ^ n), hdx n, mul_assoc, ← mul_assoc (x ^ n),
        ← pow_succ, ← pow_add]
      congr 2
      omega
  have ht : d ^ (k + 1) = d ^ (k + 1) * x ^ (k + 1) * d ^ (k + 1) := by
    conv_lhs => rw [key (k + 1)]
    rw [(Commute.pow_pow (hd x) (k + 1) (k + 1)).eq, mul_assoc, ← pow_add]
  have hc : ∀ g : R, g * d ^ (k + 1) = d ^ (k + 1) * g := fun g =>
    ((Commute.pow_left (hd g) (k + 1))).eq.symm
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hc ht
  exact ⟨k, v, hv⟩

/-- **The centre of a left semi-Artinian ring is semi-Artinian.** -/
theorem center (hsa : P_177.left R) : P_177.left (Subring.center R) := by
  dsimp only [P_177, RingProperty.left]
  intro NZ hNZ
  -- Zorn: a left ideal `L₀` of `R` maximal with `L₀ ∩ Z ⊆ NZ`.
  set F : Set (Ideal R) := {L | ∀ c : Subring.center R, (c : R) ∈ L → c ∈ NZ} with hF
  have hbot : (⊥ : Ideal R) ∈ F := fun c hc => by
    have : c = 0 := Subtype.ext (by simpa using hc)
    exact this ▸ NZ.zero_mem
  obtain ⟨L₀, -, hL₀max⟩ := zorn_le_nonempty₀ F (by
    intro c hcF hchain y hy
    refine ⟨sSup c, fun w hw => ?_, fun x hx => le_sSup hx⟩
    obtain ⟨x, hxc, hwx⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hw
    exact hcF hxc w hwx) ⊥ hbot
  have hL₀F : L₀ ∈ F := hL₀max.prop
  have hL₀top : L₀ ≠ ⊤ := fun h =>
    hNZ ((Ideal.eq_top_iff_one _).mpr (hL₀F 1 (h ▸ Submodule.mem_top)))
  obtain ⟨M, hL₀M, hML₀, hmin⟩ := hsa L₀ hL₀top
  -- `M` contains a central `z ∉ NZ`.
  obtain ⟨z, hzM, hzN⟩ : ∃ z : Subring.center R, (z : R) ∈ M ∧ z ∉ NZ := by
    by_contra hc
    push Not at hc
    exact hML₀ (le_antisymm (hL₀max.2 (fun c hc' => hc c hc') hL₀M) hL₀M)
  have hcomm : ∀ (w : Subring.center R) (a : R), (w : R) * a = a * w := fun w a =>
    (Subring.mem_center_iff.mp w.property a).symm
  -- Every `w` with `w z ∉ NZ` is invertible modulo the colon ideal `(NZ : z)`.
  have hkey : ∀ w : Subring.center R, w * z ∉ NZ →
      ∃ w' : Subring.center R, (1 - w' * w) * z ∈ NZ := by
    intro w hwz
    have hwzL : (w : R) * z ∉ L₀ := fun h => hwz (hL₀F (w * z) h)
    -- `w` is injective on `M ⧸ L₀`.
    set K : Ideal R :=
      { carrier := {m | m ∈ M ∧ (w : R) * m ∈ L₀}
        zero_mem' := ⟨M.zero_mem, by simp⟩
        add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, by rw [mul_add]; exact L₀.add_mem ha.2 hb.2⟩
        smul_mem' := fun c m hm => ⟨M.smul_mem c hm.1, by
          rw [smul_eq_mul, ← mul_assoc, hcomm w c, mul_assoc]; exact L₀.mul_mem_left c hm.2⟩ }
      with hK
    have hL₀K : L₀ ≤ K := fun m hm => ⟨hL₀M hm, L₀.mul_mem_left _ hm⟩
    have hKeq : K = L₀ := by
      rcases hmin K hL₀K (fun m hm => hm.1) with h | h
      · exact h
      · exact absurd (h ▸ hzM : (z : R) ∈ K).2 hwzL
    have hinj : ∀ m ∈ M, (w : R) * m ∈ L₀ → m ∈ L₀ := fun m hm hwm =>
      hKeq ▸ (⟨hm, hwm⟩ : m ∈ K)
    have hinjn : ∀ n : ℕ, ∀ m ∈ M, (w : R) ^ n * m ∈ L₀ → m ∈ L₀ := by
      intro n
      induction n with
      | zero => intro m _ h; simpa using h
      | succ n ih =>
        intro m hm h
        rw [pow_succ, mul_assoc] at h
        exact hinj m hm (ih _ (M.mul_mem_left _ hm) h)
    obtain ⟨k, v, hv⟩ := exists_pow_weakInverse hsa (d := (w : R)) (hcomm w)
    refine ⟨v * w ^ k, hL₀F _ ?_⟩
    have hmem : ((1 - v * w ^ k * w) * z : Subring.center R) = (1 - (v : R) * (w : R) ^ (k + 1))
        * (z : R) := by
      push_cast; rw [pow_succ, mul_assoc]
    rw [hmem]
    refine hinjn (k + 1) _ (M.mul_mem_left _ hzM) ?_
    have : (w : R) ^ (k + 1) * ((1 - (v : R) * (w : R) ^ (k + 1)) * z) = 0 := by
      rw [← mul_assoc, mul_sub, mul_one, ← mul_assoc, ← hv, sub_self, zero_mul]
    rw [this]; exact L₀.zero_mem
  -- `NZ ⊔ (z)` covers `NZ`.
  refine ⟨NZ ⊔ Ideal.span {z}, le_sup_left, fun h => hzN (h ▸ Submodule.mem_sup_right
    (Ideal.mem_span_singleton_self z)), fun M' hNM' hM' => ?_⟩
  by_cases hM'N : M' ≤ NZ
  · exact Or.inl (le_antisymm hM'N hNM')
  right
  obtain ⟨a, haM', haN⟩ := Set.not_subset.mp hM'N
  obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp (hM' haM')
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_eq_mul] at haM' haN
  have hcz : c * z ∉ NZ := fun h => haN (NZ.add_mem hn h)
  obtain ⟨w', hw'⟩ := hkey c hcz
  have hz : z ∈ M' := by
    have hcz' : c * z ∈ M' := by simpa using M'.sub_mem haM' (hNM' hn)
    have : z = (1 - w' * c) * z + w' * (c * z) := by ring
    rw [this]
    exact M'.add_mem (hNM' hw') (M'.mul_mem_left w' hcz')
  exact le_antisymm hM' (sup_le hNM' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)))

end SemiArtinianCenter

end DartLean
