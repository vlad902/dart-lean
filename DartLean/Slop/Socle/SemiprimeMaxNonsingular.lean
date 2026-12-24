module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

/-! # Countable semiprime left max rings are left nonsingular

This file proves `T_102691`: a countable semiprime left max ring is left nonsingular.  The proof
is a cardinal argument: a nonzero left singular element yields a descending chain of two-sided
ideals, a direct limit divisible by all of them, an injective hull, and finally an injection
`Set ℕ → R`, contradicting countability.  No published source is known.
-/

universe u

namespace DartLean
namespace SemiprimeMaxNonsingular

variable {R : Type u} [Ring R]

/-- State of the recursive construction: a nonzero singular element lying in a chosen
two-sided ideal. -/
structure Node (R : Type u) [Ring R] where
  p : R
  J : TwoSidedIdeal R
  hp0 : p ≠ 0
  hpZ : IsEssential (leftAnnihilator {p})
  hpJ : p ∈ J

/-- One recursive step: produce `p' = p * b`, `h` with `h * p ≠ 0`, `h * p' = 0`, and a new
two-sided ideal `J' = span {h * p} ⊆ J` containing `p'` and `b`. -/
structure Step (s : Node R) where
  next : Node R
  h : R
  b : R
  hle : next.J ≤ s.J
  hspan : next.J = TwoSidedIdeal.span {h * s.p}
  hb : b ∈ next.J
  hpeq : next.p = s.p * b
  hh : h * s.p ≠ 0
  hkill : h * next.p = 0

lemma semiprime_exists_mul_ne_zero (h11 : P_11 R) {a : R} (ha : a ≠ 0) :
    ∃ r : R, a * r * a ≠ 0 := by
  by_contra! h
  exact ha (h11 a h)

lemma smul_top_range_eq_range (I : Ideal R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (h : I • (⊤ : Submodule R M) = ⊤) :
    I • LinearMap.range φ = LinearMap.range φ := by
  have hm := congrArg (Submodule.map φ) h
  rwa [Submodule.map_smul'', Submodule.map_top] at hm

/-- The recursive step exists. -/
lemma step_exists (h11 : P_11 R) (s : Node R) : Nonempty (Step s) := by
  classical
  let p := s.p
  obtain ⟨r, hr⟩ := semiprime_exists_mul_ne_zero h11 s.hp0
  let w := p * r * p
  have hw0 : w ≠ 0 := hr
  obtain ⟨t, ht⟩ := semiprime_exists_mul_ne_zero h11 hw0
  let q := w * t * p * r
  have hqp : q * p = w * t * w := by
    simp only [q, w]
    noncomm_ring
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, zero_mul] at hqp
    exact ht (by simpa [w] using hqp.symm)
  have hK : Submodule.span R {q} ≠ ⊥ := by
    rw [ne_eq, Submodule.span_singleton_eq_bot]
    exact hq0
  have hinter := s.hpZ (Submodule.span R {q}) hK
  obtain ⟨z, hzi, hz0⟩ := (Submodule.ne_bot_iff _).mp hinter
  obtain ⟨hzl, hzs⟩ := Submodule.mem_inf.mp hzi
  rw [mem_leftAnnihilator_singleton] at hzl
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hzs
  simp only [smul_eq_mul] at hzl
  have hyq : y * q ≠ 0 := by
    intro h0
    exact hz0 (by simpa [smul_eq_mul] using h0)
  let h := y * w * t
  have hhp : h * p ≠ 0 := by
    intro h0
    apply hyq
    calc y * q = h * p * r := by simp only [h, q]; noncomm_ring
      _ = 0 := by rw [h0, zero_mul]
  have hhw : h * w = 0 := by
    calc h * w = y * q * p := by simp only [h, q, w]; noncomm_ring
      _ = 0 := hzl
  -- Find `s` with `w * s * (h * p) ≠ 0`.
  have hs_exists : ∃ s' : R, w * s' * (h * p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hhp
    apply h11 (h * p)
    intro u
    calc (h * p) * u * (h * p) = y * (w * (t * p * u) * (h * p)) := by
          simp only [h]; noncomm_ring
      _ = 0 := by rw [hcon (t * p * u), mul_zero]
  obtain ⟨s', hs'⟩ := hs_exists
  let b := r * p * s' * h * p
  have hpb : p * b = w * s' * (h * p) := by
    simp only [b, w]
    noncomm_ring
  have hpb0 : p * b ≠ 0 := by rw [hpb]; exact hs'
  have hJspan : TwoSidedIdeal.span {h * p} ≤ s.J := by
    rw [TwoSidedIdeal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hwJ : w ∈ s.J := by
      have : p * r ∈ s.J := TwoSidedIdeal.mul_mem_right s.J p r s.hpJ
      exact TwoSidedIdeal.mul_mem_right s.J (p * r) p this
    have hhJ : h ∈ s.J := by
      have h1 : y * w ∈ s.J := TwoSidedIdeal.mul_mem_left s.J y w hwJ
      exact TwoSidedIdeal.mul_mem_right s.J (y * w) t h1
    exact TwoSidedIdeal.mul_mem_right s.J h p hhJ
  let J' : TwoSidedIdeal R := TwoSidedIdeal.span {h * p}
  have hbJ' : b ∈ J' := by
    have h1 : h * p ∈ J' := TwoSidedIdeal.subset_span (Set.mem_singleton _)
    simpa only [b, mul_assoc] using
      TwoSidedIdeal.mul_mem_left J' (r * p * s') (h * p) h1
  have hJ'J : J' ≤ s.J := hJspan
  have hp'0 : p * b ≠ 0 := hpb0
  have hp'Z : IsEssential (leftAnnihilator {p * b}) :=
    isEssential_leftAnnihilator_mul_right s.hpZ b
  have hp'J : p * b ∈ J' := TwoSidedIdeal.mul_mem_left J' p b hbJ'
  have hkill : h * (p * b) = 0 := by
    rw [hpb]
    calc h * (w * s' * (h * p)) = h * w * s' * (h * p) := by noncomm_ring
      _ = 0 := by rw [hhw, zero_mul, zero_mul]
  refine ⟨{
    next := ⟨p * b, J', hp'0, hp'Z, hp'J⟩
    h := h
    b := b
    hle := hJ'J
    hspan := rfl
    hb := hbJ'
    hpeq := rfl
    hh := hhp
    hkill := hkill }⟩

/-! ### A direct limit along varying right multipliers -/

section Colim

/-- `bprod b i k = b i * b (i+1) * ... * b (i+k-1)`. -/
noncomputable def bprod (b : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => bprod b i k * b (i + k)

@[simp] theorem bprod_zero (b : ℕ → R) (i : ℕ) : bprod b i 0 = 1 := rfl

@[simp] theorem bprod_succ (b : ℕ → R) (i k : ℕ) :
    bprod b i (k + 1) = bprod b i k * b (i + k) := rfl

theorem bprod_add (b : ℕ → R) (i a d : ℕ) :
    bprod b i (a + d) = bprod b i a * bprod b (i + a) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, bprod_succ, ih, bprod_succ, ← mul_assoc]
    congr 2
    omega

/-- The transition map `x ↦ x * bprod b i (j - i)` of the direct system. -/
noncomputable def sysMap (b : ℕ → R) (i j : ℕ) (_hij : i ≤ j) : R →ₗ[R] R :=
  LinearMap.mulRight R (bprod b i (j - i))

@[simp] theorem sysMap_apply (b : ℕ → R) (i j : ℕ) (_hij : i ≤ j) (x : R) :
    sysMap b i j _hij x = x * bprod b i (j - i) := rfl

noncomputable instance directedSystem (b : ℕ → R) :
    DirectedSystem (fun _ : ℕ => R) (fun i j h => ⇑(sysMap b i j h)) where
  map_self := by
    intro i x
    simp [sysMap]
  map_map := by
    intro k j i hij hjk x
    simp only [sysMap_apply, mul_assoc]
    have hbj : bprod b j (k - j) = bprod b (i + (j - i)) (k - j) := by
      rw [Nat.add_sub_of_le hij]
    rw [hbj, ← bprod_add]
    congr 2
    omega

/-- The direct limit of `R --·b i--> R --·b (i+1)--> ⋯`. -/
abbrev Colim (b : ℕ → R) : Type u :=
  Module.DirectLimit (fun _ : ℕ => R) (sysMap b)

noncomputable def ofb (b : ℕ → R) (n : ℕ) : R →ₗ[R] Colim b :=
  Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (sysMap b) n

/-- The image of `1` at stage `n`. -/
noncomputable def u (b : ℕ → R) (n : ℕ) : Colim b := ofb b n 1

theorem ofb_eq_smul (b : ℕ → R) (n : ℕ) (r : R) : ofb b n r = r • u b n := by
  rw [u, ← LinearMap.map_smul, smul_eq_mul, mul_one]

theorem u_succ (b : ℕ → R) (n : ℕ) : u b n = b n • u b (n + 1) := by
  have h := Module.DirectLimit.of_f (R := R) (ι := ℕ) (G := fun _ : ℕ => R)
    (f := sysMap b) (i := n) (j := n + 1) (hij := Nat.le_succ n) (x := (1 : R))
  have hsys : sysMap b n (n + 1) (Nat.le_succ n) 1 = b n := by
    simp [sysMap, bprod]
  rw [hsys] at h
  have h' : ofb b (n + 1) (b n) = u b n := by
    change (Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (sysMap b) (n + 1)) (b n) =
      (Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (sysMap b) n) 1
    exact h
  calc u b n = ofb b (n + 1) (b n) := h'.symm
    _ = b n • u b (n + 1) := ofb_eq_smul b (n + 1) (b n)

theorem u_eq_bprod_smul (b : ℕ → R) (n k : ℕ) :
    u b n = bprod b n k • u b (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, u_succ b (n + k), smul_smul, bprod_succ, Nat.add_assoc]

theorem exists_eq_smul_u (b : ℕ → R) (z : Colim b) :
    ∃ (n : ℕ) (x : R), x • u b n = z := by
  obtain ⟨n, x, hx⟩ := Module.DirectLimit.exists_of (f := sysMap b) z
  refine ⟨n, x, ?_⟩
  rw [← ofb_eq_smul]
  exact hx

theorem smul_top_eq_top_of_mem (b : ℕ → R) (J : ℕ → TwoSidedIdeal R)
    (hle : ∀ n, J (n + 1) ≤ J n) (hb : ∀ n, b n ∈ J (n + 1)) (m : ℕ) :
    (J m).asIdeal • (⊤ : Submodule R (Colim b)) = ⊤ := by
  have hanti : Antitone J := antitone_nat_of_succ_le hle
  rw [eq_top_iff]
  intro z _
  obtain ⟨n, x, hz⟩ := exists_eq_smul_u b z
  rw [← hz]
  let k := m - n
  have hnk : m ≤ n + k := by omega
  have hu : u b n ∈ (J m).asIdeal • (⊤ : Submodule R (Colim b)) := by
    rw [u_eq_bprod_smul b n k, u_succ b (n + k)]
    have hbn : b (n + k) ∈ (J m).asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (hanti (by omega : m ≤ n + k + 1) (hb (n + k)))
    exact Submodule.smul_mem _ (bprod b n k)
      (Submodule.smul_mem_smul hbn Submodule.mem_top)
  exact Submodule.smul_mem _ x hu

end Colim

/-! ### A triangular independent family in the free module -/

section Free

/-- The vector `e_i - b_i e_{i+1}` in the free left `R`-module `ℕ →₀ R`. -/
noncomputable def wvec (b : ℕ → R) (i : ℕ) : ℕ →₀ R :=
  Finsupp.single i 1 - Finsupp.single (i + 1) (b i)

theorem linearIndependent_wvec (b : ℕ → R) : LinearIndependent R (wvec b) := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  by_contra hg0
  let n := g.support.min' (Finsupp.support_nonempty_iff.mpr hg0)
  have hn_mem : n ∈ g.support := Finset.min'_mem _ _
  have hmin : ∀ i ∈ g.support, n ≤ i := fun i hi => Finset.min'_le _ _ hi
  have hgn : g n ≠ 0 := Finsupp.mem_support_iff.mp hn_mem
  have hsum : (Finsupp.linearCombination R (wvec b) g) n
      = ∑ i ∈ g.support, (g i • wvec b i) n := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finsupp.finsetSum_apply g.support (fun x => g x • wvec b x) n
  have hterm (i : ℕ) (hi : i ∈ g.support) (hne : i ≠ n) : (g i • wvec b i) n = 0 := by
    have hni : n < i := lt_of_le_of_ne (hmin i hi) (Ne.symm hne)
    simp only [wvec, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne (by omega : (n : ℕ) ≠ i),
      Finsupp.single_eq_of_ne (by omega : (n : ℕ) ≠ i + 1), mul_zero, sub_zero]
  have hcoord : (Finsupp.linearCombination R (wvec b) g) n = g n := by
    rw [hsum, Finset.sum_eq_single n (fun i hi hne => hterm i hi hne)
      (fun hn => (hn hn_mem).elim)]
    simp [wvec]
  have hval : (Finsupp.linearCombination R (wvec b) g) n = 0 := by
    rw [show ((Finsupp.linearCombination R (wvec b) g) : ℕ →₀ R) = 0 from hg]
    rfl
  rw [hcoord] at hval
  exact hgn hval

end Free

/-- Main cardinal argument: a nonzero singular element in a countable semiprime left max ring
gives a contradiction. -/
theorem false_of_singular [Countable R] (h11 : P_11 R) (hmax : P_148.left R)
    (p0 : R) (hp00 : p0 ≠ 0) (hp0Z : IsEssential (leftAnnihilator {p0})) : False := by
  classical
  let stepFn : (s : Node R) → Step s := fun s => Classical.choice (step_exists h11 s)
  let node0 : Node R := ⟨p0, ⊤, hp00, hp0Z, trivial⟩
  let node : ℕ → Node R := fun n => Nat.rec node0 (fun _ prev => (stepFn prev).next) n
  let p : ℕ → R := fun n => (node n).p
  let J : ℕ → TwoSidedIdeal R := fun n => (node n).J
  let hh : ℕ → R := fun n => (stepFn (node n)).h
  let bb : ℕ → R := fun n => (stepFn (node n)).b
  have hpeq (n : ℕ) : p (n + 1) = p n * bb n := (stepFn (node n)).hpeq
  have hle (n : ℕ) : J (n + 1) ≤ J n := (stepFn (node n)).hle
  have hbJ (n : ℕ) : bb n ∈ J (n + 1) := (stepFn (node n)).hb
  have hspan (n : ℕ) : J (n + 1) = TwoSidedIdeal.span {hh n * p n} :=
    (stepFn (node n)).hspan
  have hkill (n : ℕ) : hh n * p (n + 1) = 0 := (stepFn (node n)).hkill
  have hJanti : Antitone J := antitone_nat_of_succ_le hle
  have hp_ne (n : ℕ) : p n ≠ 0 := (node n).hp0
  have hp_bprod : ∀ n, p n = p 0 * bprod bb 0 n := by
    intro n
    induction n with
    | zero => simp [bprod]
    | succ n ih =>
      rw [hpeq n, ih, mul_assoc, bprod_succ]
      simp
  have hp0u0 : p 0 • u bb 0 ≠ 0 := by
    intro h0
    have hz : ofb bb 0 (p 0) = 0 := by
      rw [ofb_eq_smul]
      exact h0
    obtain ⟨j, h0j, hjeq⟩ := Module.DirectLimit.of.zero_exact (f := sysMap bb) hz
    simp only [sysMap_apply, Nat.sub_zero] at hjeq
    rw [← hp_bprod j] at hjeq
    exact hp_ne j hjeq
  obtain ⟨E, _, _, ι, hιinj, hEinj⟩ :=
    exists_injective_embedding (R := R) (Colim bb)
  let X : Submodule R E :=
    ⨆ (Y : {Y : Submodule R E // ∀ m, (J m).asIdeal • Y = Y}), (Y : Submodule R E)
  have hXdiv : ∀ m, (J m).asIdeal • X = X := by
    intro m
    dsimp only [X]
    rw [Submodule.smul_iSup]
    refine iSup_congr fun Y => ?_
    exact Y.property m
  have hXmax : ∀ Y : Submodule R E, (∀ m, (J m).asIdeal • Y = Y) → Y ≤ X := by
    intro Y hY
    exact le_iSup (fun Y : {Y : Submodule R E // ∀ m, (J m).asIdeal • Y = Y} =>
      (Y : Submodule R E)) ⟨Y, hY⟩
  have hrange_div : ∀ m, (J m).asIdeal • LinearMap.range ι = LinearMap.range ι :=
    fun m => smul_top_range_eq_range (J m).asIdeal ι
      (smul_top_eq_top_of_mem bb J hle hbJ m)
  have hKleX : LinearMap.range ι ≤ X := hXmax _ hrange_div
  have hXnt : Nontrivial X := by
    refine nontrivial_of_ne ⟨ι (p 0 • u bb 0), hKleX ⟨p 0 • u bb 0, rfl⟩⟩ 0 ?_
    intro h
    exact hp0u0 (hιinj (by simpa using congrArg Subtype.val h))
  obtain ⟨N, hN⟩ := hmax X hXnt
  let T := X ⧸ N
  have hTsimple : IsSimpleModule R T := isSimpleModule_iff_isCoatom.mpr hN
  have hTnt : Nontrivial T := IsSimpleModule.nontrivial R T
  let π : X →ₗ[R] T := N.mkQ
  have hπsurj : Function.Surjective π := N.mkQ_surjective
  have hXdiv_top : ∀ m, (J m).asIdeal • (⊤ : Submodule R X) = ⊤ := by
    intro m
    have h := Submodule.comap_smul'' (f := X.subtype) X.subtype_injective
      (p := X) (by rw [Submodule.range_subtype]) (I := (J m).asIdeal)
    rw [hXdiv m, Submodule.comap_subtype_self] at h
    exact h.symm
  have hJT : ∀ m, (J m).asIdeal • (⊤ : Submodule R T) = ⊤ := by
    intro m
    have h := smul_top_range_eq_range (J m).asIdeal π (hXdiv_top m)
    rwa [LinearMap.range_eq_top.mpr hπsurj] at h
  have hact : ∀ n : ℕ, ∃ t : T, (hh n * p n) • t ≠ 0 := by
    intro n
    by_contra hcon
    push Not at hcon
    have hann : J (n + 1) ≤ (Module.annihilator R T).toTwoSided := by
      rw [hspan n, TwoSidedIdeal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Ideal.mem_toTwoSided.mpr (by rw [Module.mem_annihilator]; exact hcon)
    have hbot : (J (n + 1)).asIdeal • (⊤ : Submodule R T) = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro r hr t ht
      have hrJ : r ∈ J (n + 1) := TwoSidedIdeal.mem_asIdeal.mp hr
      have hrAnn : r ∈ Module.annihilator R T :=
        Ideal.mem_toTwoSided.mp (hann hrJ)
      rw [Module.mem_annihilator] at hrAnn
      simpa using hrAnn t
    have htopbot : (⊥ : Submodule R T) = ⊤ := by rw [← hbot, hJT (n + 1)]
    obtain ⟨t0, ht0⟩ := exists_ne (0 : T)
    have hmem : t0 ∈ (⊥ : Submodule R T) := htopbot ▸ Submodule.mem_top
    exact ht0 (by simpa using hmem)
  have hv_exists : ∀ n : ℕ, ∃ v : X, (hh n * p n) • π v ≠ 0 := by
    intro n
    obtain ⟨t, ht⟩ := hact n
    obtain ⟨v, hv⟩ := hπsurj t
    exact ⟨v, by rwa [hv]⟩
  choose v hv using hv_exists
  let F := ℕ →₀ R
  let w : ℕ → F := wvec bb
  have hw_li : LinearIndependent R w := linearIndependent_wvec bb
  let L : (ℕ →₀ R) →ₗ[R] F := Finsupp.linearCombination R w
  have hL_inj : Function.Injective L := hw_li.finsuppLinearCombination_injective
  let ψ (ε : Set ℕ) : (ℕ →₀ R) →ₗ[R] E :=
    Finsupp.linearCombination R (fun i => if i ∈ ε then (v i : E) else 0)
  have hψ_exists (ε : Set ℕ) : ∃ G : F →ₗ[R] E, ∀ l : ℕ →₀ R, G (L l) = ψ ε l := by
    obtain ⟨G, hG⟩ := (Module.Baer.of_injective hEinj).extension_property
      (M := ℕ →₀ R) (N := F) L hL_inj (ψ ε)
    exact ⟨G, fun l => LinearMap.congr_fun hG l⟩
  choose G hG using hψ_exists
  let xx (ε : Set ℕ) (i : ℕ) : E := G ε (Finsupp.single i 1)
  have hxx_w (ε : Set ℕ) (i : ℕ) : G ε (w i) = if i ∈ ε then (v i : E) else 0 := by
    have h1 := hG ε (Finsupp.single i 1)
    simpa [L, ψ] using h1
  have hxx_rel (ε : Set ℕ) (i : ℕ) :
      xx ε i - bb i • xx ε (i + 1) = if i ∈ ε then (v i : E) else 0 := by
    have hwdef : w i = Finsupp.single i 1 - bb i • Finsupp.single (i + 1) (1 : R) := by
      simp only [w, wvec]
      rw [Finsupp.smul_single_one]
    have hGlin : G ε (w i) =
        G ε (Finsupp.single i 1) - bb i • G ε (Finsupp.single (i + 1) 1) := by
      rw [hwdef, map_sub, map_smul]
    rw [hxx_w] at hGlin
    simpa only [xx] using hGlin.symm
  have hxx_mem_X : ∀ (ε : Set ℕ) (i : ℕ), xx ε i ∈ X := by
    intro ε i
    let Y : Submodule R E := X ⊔ Submodule.span R (Set.range (xx ε))
    have hYdiv : ∀ m, (J m).asIdeal • Y = Y := by
      intro m
      refine le_antisymm Submodule.smul_le_right ?_
      rw [sup_le_iff]
      constructor
      · calc X = (J m).asIdeal • X := (hXdiv m).symm
          _ ≤ (J m).asIdeal • Y := Submodule.smul_mono le_rfl le_sup_left
      · rw [Submodule.span_le]
        rintro e ⟨j, rfl⟩
        have hv_mem : ∀ k, (if k ∈ ε then (v k : E) else 0) ∈ (J m).asIdeal • Y := by
          intro k
          split_ifs
          · have hvX : (v k : E) ∈ X := (v k).property
            have hv_s : (v k : E) ∈ (J m).asIdeal • X := by
              rw [hXdiv m]
              exact hvX
            exact (Submodule.smul_mono le_rfl le_sup_left) hv_s
          · exact Submodule.zero_mem _
        have hstep_down : ∀ k, xx ε (k + 1) ∈ (J m).asIdeal • Y →
            xx ε k ∈ (J m).asIdeal • Y := by
          intro k hk
          have hrel := hxx_rel ε k
          have heq : xx ε k = (if k ∈ ε then (v k : E) else 0) + bb k • xx ε (k + 1) := by
            rw [← hrel, sub_add_cancel]
          rw [heq]
          exact Submodule.add_mem _ (hv_mem k) (Submodule.smul_mem _ (bb k) hk)
        let N := max j m
        have hmN : m ≤ N := le_max_right j m
        have htail : xx ε N ∈ (J m).asIdeal • Y := by
          have hrel := hxx_rel ε N
          have heq : xx ε N = (if N ∈ ε then (v N : E) else 0) + bb N • xx ε (N + 1) := by
            rw [← hrel, sub_add_cancel]
          rw [heq]
          refine Submodule.add_mem _ (hv_mem N) ?_
          have hbN0 : bb N ∈ J m := hJanti (Nat.le_succ_of_le hmN) (hbJ N)
          have hbN : bb N ∈ (J m).asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hbN0
          have hxN1Y : xx ε (N + 1) ∈ Y :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨N + 1, rfl⟩)
          exact Submodule.smul_mem_smul hbN hxN1Y
        have hjN : j ≤ N := le_max_left j m
        induction hjN using Nat.decreasingInduction with
        | of_succ k _ ih => exact hstep_down k ih
        | self => exact htail
    have hYleX : Y ≤ X := hXmax Y hYdiv
    exact hYleX (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  let yseq (ε : Set ℕ) (i : ℕ) : X := ⟨xx ε i, hxx_mem_X ε i⟩
  have hrecX (ε : Set ℕ) (i : ℕ) :
      yseq ε i = (if i ∈ ε then v i else 0) + bb i • yseq ε (i + 1) := by
    apply Subtype.ext
    simp only [yseq, Submodule.coe_add, Submodule.coe_smul]
    split_ifs with h
    · have hrel := hxx_rel ε i
      rw [show (if i ∈ ε then (v i : E) else 0) = (v i : E) from by simp [h]] at hrel
      rw [← hrel, sub_add_cancel]
    · have hrel := hxx_rel ε i
      rw [show (if i ∈ ε then (v i : E) else 0) = 0 from by simp [h]] at hrel
      change xx ε i = (0 : E) + bb i • xx ε (i + 1) at *
      rw [zero_add]
      exact eq_of_sub_eq_zero hrel
  have hmap_inj : Function.Injective (fun ε : Set ℕ => π (yseq ε 0)) := by
    intro ε ε' heq
    by_contra hne
    have hdiff : ∃ n : ℕ, (n ∈ ε) ≠ (n ∈ ε') := by
      by_contra hcon
      apply hne
      ext n
      exact iff_of_eq (not_ne_iff.mp (not_exists.mp hcon n))
    let n := Nat.find hdiff
    have hn_diff : (n ∈ ε) ≠ (n ∈ ε') := Nat.find_spec hdiff
    have hsame : ∀ i < n, (i ∈ ε) ↔ (i ∈ ε') := fun i hi =>
      iff_of_eq (not_ne_iff.mp (Nat.find_min hdiff hi))
    let d : ℕ → X := fun i => yseq ε i - yseq ε' i
    have hstep_zero : ∀ i, ((i ∈ ε) ↔ (i ∈ ε')) → d i = bb i • d (i + 1) := by
      intro i hiff
      dsimp only [d]
      rw [hrecX ε i, hrecX ε' i]
      by_cases hi : i ∈ ε
      · have hi' : i ∈ ε' := hiff.mp hi
        simp only [hi, hi', ite_true]
        rw [smul_sub]
        abel
      · have hi' : i ∉ ε' := fun h => hi (hiff.mpr h)
        simp only [hi, hi', ite_false, zero_add]
        rw [smul_sub]
    have hchain : ∀ k ≤ n, p 0 • d 0 = p k • d k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_le hk
        have hstep : d k = bb k • d (k + 1) := hstep_zero k (hsame k hk')
        calc p 0 • d 0 = p k • d k := ih (Nat.le_of_lt hk')
          _ = p k • (bb k • d (k + 1)) := by rw [hstep]
          _ = p (k + 1) • d (k + 1) := by rw [smul_smul, ← hpeq k]
    have hp0d : p 0 • d 0 = p n • d n := hchain n le_rfl
    have hπeq : π (yseq ε 0) = π (yseq ε' 0) := heq
    have hleft_zero : π ((hh n * p 0) • d 0) = 0 := by
      dsimp only [d]
      rw [map_smul, map_sub, hπeq, sub_self, smul_zero]
    rcases (em (n ∈ ε)) with hnε | hnε
    · have hnε' : n ∉ ε' := fun h => hn_diff (propext (iff_of_true hnε h))
      have hdn : d n = v n + bb n • d (n + 1) := by
        dsimp only [d]
        rw [hrecX ε n, hrecX ε' n]
        simp only [hnε, hnε', ite_true, ite_false, zero_add]
        rw [smul_sub]
        abel
      have hpnd : p n • d n = p n • v n + p (n + 1) • d (n + 1) := by
        rw [hdn, smul_add, smul_smul, ← hpeq n]
      have hEqX : (hh n * p 0) • d 0 = (hh n * p n) • v n := by
        calc (hh n * p 0) • d 0
            = hh n • (p 0 • d 0) := by rw [mul_smul]
          _ = hh n • (p n • d n) := by rw [hp0d]
          _ = hh n • (p n • v n + p (n + 1) • d (n + 1)) := by rw [hpnd]
          _ = (hh n * p n) • v n + (hh n * p (n + 1)) • d (n + 1) := by
                rw [smul_add, smul_smul, smul_smul]
          _ = (hh n * p n) • v n := by rw [hkill n, zero_smul, add_zero]
      have hright_zero : π ((hh n * p n) • v n) = 0 := by
        rw [← hEqX, hleft_zero]
      rw [map_smul] at hright_zero
      exact hv n hright_zero
    · have hnε' : n ∈ ε' := by
        by_contra h; exact hn_diff (propext (iff_of_false hnε h))
      have hdn : d n = -v n + bb n • d (n + 1) := by
        dsimp only [d]
        rw [hrecX ε n, hrecX ε' n]
        simp only [hnε, hnε', ite_true, ite_false, zero_add]
        rw [smul_sub]
        abel
      have hpnd : p n • d n = -(p n • v n) + p (n + 1) • d (n + 1) := by
        rw [hdn, smul_add, smul_neg, smul_smul, ← hpeq n]
      have hEqX : (hh n * p 0) • d 0 = -((hh n * p n) • v n) := by
        calc (hh n * p 0) • d 0
            = hh n • (p 0 • d 0) := by rw [mul_smul]
          _ = hh n • (p n • d n) := by rw [hp0d]
          _ = hh n • (-(p n • v n) + p (n + 1) • d (n + 1)) := by rw [hpnd]
          _ = -((hh n * p n) • v n) + (hh n * p (n + 1)) • d (n + 1) := by
                rw [smul_add, smul_neg, smul_smul, smul_smul]
          _ = -((hh n * p n) • v n) := by rw [hkill n, zero_smul, add_zero]
      have hright_zero : π (-((hh n * p n) • v n)) = 0 := by
        rw [← hEqX, hleft_zero]
      rw [map_neg, neg_eq_zero, map_smul] at hright_zero
      exact hv n hright_zero
  obtain ⟨s, hs⟩ := exists_ne (0 : T)
  have hsurj := IsSimpleModule.toSpanSingleton_surjective (R := R) (M := T) hs
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat R
  have hFinj : Function.Injective
      (g ∘ Function.surjInv hsurj ∘ fun ε : Set ℕ => π (yseq ε 0)) :=
    hg.comp ((Function.injective_surjInv hsurj).comp hmap_inj)
  exact Function.cantor_injective _ hFinj


/-- **T_102691**: a countable semiprime left max ring is left nonsingular. -/
theorem P_73_left_of_P_11_of_P_148_left_of_P_149 :
    P_11 R → P_148.left R → P_149 R → P_73.left R := by
  intro h11 hmax hc
  have : Countable R := hc
  intro x hx
  by_contra hx0
  exact false_of_singular h11 hmax x (by simpa using hx0) hx

end SemiprimeMaxNonsingular

end DartLean
