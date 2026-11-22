module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_141.Def


@[expose] public section

universe u

namespace DartLean

/-! # `T_100859` — commutative ∧ self-injective ∧ π-regular ⟹ J-1

**Proof.**  Let `R` be commutative, self-injective and π-regular, `N` its nilradical.
0. *Gluing.*  If `L, L' : M → R` are linear with `ker L ≤ ker L'`, then `L' = c · L` for some `c`
   (extend `L ∘ (L)⁻¹ : im L → R` along `im L ⊆ R` by injectivity).
1. *Largest idempotent killing `j`.*  For `j ∈ R`, gluing `(c, r) ↦ Σ c_f f + r j` to
   `(c, r) ↦ Σ c_f f` (over idempotents `f` with `f j = 0`; the kernel condition holds because a
   finite join of such `f` still kills `j`) gives `c` with `c f = f` and `c j = 0`.  With
   `cⁿ x cⁿ = cⁿ`, `e_j = cⁿ x` is an idempotent with `e_j j = 0` and `e_j f = f` for all such `f`.
2. *A maximal orthogonal family.*  Call an idempotent `f ≠ 0` *good* (for a nilpotent `j_f`) if
   `h f j_f = 0 ⟹ h f = 0` for every idempotent `h`.  Zorn gives a maximal pairwise-orthogonal set
   `T` of good idempotents.  Gluing `Σ c_f f ↦ Σ c_f j_f f` (well defined by orthogonality) gives
   `j*` with `j* f = j_f f`.  With `j*ⁿ x j*ⁿ = j*ⁿ` and `e = j*ⁿ x`, `e f = (x j_fⁿ) e f` forces
   `e f = 0`, so `n* = j* (1 - e)` is nilpotent with `n* f = j_f f` for `f ∈ T`.
3. *Regular points.*  Let `R_𝔭` be regular, hence a domain, so `n*` dies in `R_𝔭`: `s n* = 0` for
   some `s ∉ 𝔭`, and π-regularity turns `s` into an idempotent `h ∉ 𝔭` with `h n* = 0`.  Then
   `h f j_f = 0`, so `h f = 0` for `f ∈ T`.  If `h j ≠ 0` for a nilpotent `j`, then
   `h (1 - e_j)` is good for `j` and orthogonal to `T`, contradicting maximality.  So `h N = 0`.
4. *Openness.*  For `𝔮 ∈ D(h)` every `a ∈ 𝔮` dies in `R_𝔮`: with `aⁿ y aⁿ = aⁿ`, `e = aⁿ y ∈ 𝔮`
   and `(1 - e) a` is nilpotent, so `h (1 - e) a = 0` with `h (1 - e) ∉ 𝔮`.  Hence `R_𝔮` is a
   field, so regular, and `D(h)` is a neighbourhood of `𝔭` in the regular locus.

Self-injectivity is used only through gluing (steps 1, 2); π-regularity turns glued elements into
idempotents and makes every localization zero-dimensional.  Our own argument.
-/

namespace T100859

variable {R : Type u} [CommRing R]

/-- Over a commutative self-injective ring, linear forms with `ker L ≤ ker L'` satisfy
`L' = c • L`. -/
theorem exists_mul_of_ker_le [Module.Injective R R] {M : Type u} [AddCommGroup M] [Module R M]
    (L L' : M →ₗ[R] R) (h : LinearMap.ker L ≤ LinearMap.ker L') :
    ∃ c : R, ∀ m, L' m = c * L m := by
  obtain ⟨g, hg⟩ := Module.Injective.out (R := R) (Q := R) ((LinearMap.ker L).liftQ L le_rfl)
    (LinearMap.ker_eq_bot.mp ((LinearMap.ker L).ker_liftQ_eq_bot L le_rfl le_rfl))
    ((LinearMap.ker L).liftQ L' h)
  refine ⟨g 1, fun m => ?_⟩
  have := hg (Submodule.Quotient.mk m)
  simp only [Submodule.liftQ_apply] at this
  rw [← this, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- π-regularity in idempotent form. -/
theorem exists_idem (h46 : P_46 R) (s : R) :
    ∃ (x : R) (n : ℕ), 0 < n ∧ IsIdempotentElem (s ^ n * x) ∧ s ^ n * x * s ^ n = s ^ n := by
  obtain ⟨x, n, hn, hx⟩ := h46 s
  refine ⟨x, n, hn, ?_, hx⟩
  change s ^ n * x * (s ^ n * x) = s ^ n * x
  rw [← mul_assoc, hx]

/-- If `s ∉ 𝔭` kills `j`, some idempotent `h ∉ 𝔭` kills `j`. -/
theorem exists_idem_not_mem (h46 : P_46 R) {p : Ideal R} [p.IsPrime] {s j : R} (hs : s ∉ p)
    (hsj : s * j = 0) : ∃ h, IsIdempotentElem h ∧ h ∉ p ∧ h * j = 0 := by
  obtain ⟨x, n, hn, he, hx⟩ := exists_idem h46 s
  refine ⟨s ^ n * x, he, fun hmem => hs (‹p.IsPrime›.mem_of_pow_mem n ?_), ?_⟩
  · rw [← hx]; exact p.mul_mem_right _ hmem
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    linear_combination (s ^ m * x) * hsj

/-- Elements of the span of idempotents killing `j` are fixed by an idempotent killing `j`. -/
theorem exists_idem_of_mem_span (j : R) (S : Set R) (hS : ∀ f ∈ S, IsIdempotentElem f ∧ f * j = 0)
    {a : R} (ha : a ∈ Submodule.span R S) : ∃ e, IsIdempotentElem e ∧ e * j = 0 ∧ e * a = a := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨x, (hS x hx).1, (hS x hx).2, (hS x hx).1⟩
  | zero => exact ⟨0, IsIdempotentElem.zero, zero_mul _, mul_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, hej, hex⟩ := hx
    obtain ⟨f, hf, hfj, hfy⟩ := hy
    refine ⟨e + f - e * f, ?_, ?_, ?_⟩
    · have he' : e * e = e := he
      have hf' : f * f = f := hf
      change (e + f - e * f) * (e + f - e * f) = e + f - e * f
      linear_combination (1 - 2 * f + f * f) * he' + (1 - e) * hf'
    · linear_combination hej + hfj - e * hfj
    · linear_combination (1 - f) * hex + (1 - e) * hfy
  | smul r x _ hx =>
    obtain ⟨e, he, hej, hex⟩ := hx
    exact ⟨e, he, hej, by rw [smul_eq_mul, mul_left_comm, hex]⟩

/-- **Largest idempotent killing `j`** (commutative, self-injective, π-regular). -/
theorem exists_max_idem [Module.Injective R R] (h46 : P_46 R) (j : R) :
    ∃ e, IsIdempotentElem e ∧ e * j = 0 ∧ ∀ f, IsIdempotentElem f → f * j = 0 → e * f = f := by
  let S : Set R := {f | IsIdempotentElem f ∧ f * j = 0}
  let v : S → R := fun f => f
  let L : ((S →₀ R) × R) →ₗ[R] R :=
    (Finsupp.linearCombination R v).coprod (LinearMap.toSpanSingleton R R j)
  let L' : ((S →₀ R) × R) →ₗ[R] R := (Finsupp.linearCombination R v).coprod 0
  have hker : LinearMap.ker L ≤ LinearMap.ker L' := by
    rintro ⟨c, r⟩ hm
    simp only [LinearMap.mem_ker, L, L', LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, LinearMap.zero_apply, add_zero] at hm ⊢
    have hmem : Finsupp.linearCombination R v c ∈ Submodule.span R (Set.range v) := by
      rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ _
    obtain ⟨e, -, hej, hea⟩ := exists_idem_of_mem_span j (Set.range v)
      (by rintro _ ⟨f, rfl⟩; exact f.property) hmem
    rw [← hea]
    linear_combination e * hm - r * hej
  obtain ⟨c, hc⟩ := exists_mul_of_ker_le L L' hker
  have hcf : ∀ f, IsIdempotentElem f → f * j = 0 → c * f = f := by
    intro f hf hfj
    have := hc (Finsupp.single ⟨f, hf, hfj⟩ 1, 0)
    simpa [L, L', v] using this.symm
  have hcj : c * j = 0 := by
    have := hc (0, 1)
    simpa [L, L'] using this.symm
  obtain ⟨x, n, hn, he, hx⟩ := exists_idem h46 c
  refine ⟨c ^ n * x, he, ?_, fun f hf hfj => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    linear_combination (c ^ m * x) * hcj
  · have hp : ∀ k : ℕ, c ^ k * f = f := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hcf f hf hfj, ih]
    have h2 : c ^ n * x * c ^ n * f = c ^ n * f := by rw [hx]
    linear_combination h2 - (c ^ n * x) * hp n + hp n

/-- **Gluing over an orthogonal family of idempotents.** -/
theorem exists_glue [Module.Injective R R] (T : Set R) (hT : ∀ f ∈ T, IsIdempotentElem f)
    (hT' : T.Pairwise fun a b => a * b = 0) (φ : R → R) : ∃ c : R, ∀ f ∈ T, c * f = φ f * f := by
  let L : (T →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun f : T => (f : R))
  let L' : (T →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun f : T => φ f * f)
  have key : ∀ (c : T →₀ R) (g : T), (g : R) * L c = c g * g := by
    intro c g
    simp only [L, Finsupp.linearCombination_apply, Finsupp.mul_sum, smul_eq_mul]
    rw [Finsupp.sum_eq_single g]
    · rw [mul_left_comm, (hT g g.property).eq]
    · intro b _ hbg
      rw [mul_left_comm, hT' g.property b.property (fun h => hbg (Subtype.ext h.symm)), mul_zero]
    · intro _; simp
  have hker : LinearMap.ker L ≤ LinearMap.ker L' := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    simp only [L', Finsupp.linearCombination_apply, smul_eq_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [mul_left_comm, ← key, hc, mul_zero, mul_zero]
  obtain ⟨c, hc⟩ := exists_mul_of_ker_le L L' hker
  exact ⟨c, fun f hf => by simpa [L, L'] using (hc (Finsupp.single ⟨f, hf⟩ 1)).symm⟩

/-- An idempotent `f ≠ 0` is *good* if it is "fully supported" for some nilpotent `j`:
`h f j = 0 ⟹ h f = 0` for every idempotent `h`. -/
def Good (f : R) : Prop :=
  IsIdempotentElem f ∧ f ≠ 0 ∧
    ∃ j, IsNilpotent j ∧ ∀ h, IsIdempotentElem h → h * f * j = 0 → h * f = 0

/-- If `g = y g` with `y` nilpotent then `g = 0`. -/
theorem eq_zero_of_eq_mul {y g : R} (hy : IsNilpotent y) (h : g = y * g) : g = 0 := by
  obtain ⟨m, hm⟩ := hy
  have : ∀ k : ℕ, g = y ^ k * g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, ← h, ← ih]
  rw [this m, hm, zero_mul]

/-- **Step 3.**  At a regular point `𝔭` some idempotent `h ∉ 𝔭` kills the nilradical. -/
theorem exists_idem_ann_nil [Module.Injective R R] (h46 : P_46 R) (p : PrimeSpectrum R)
    (hp : p ∈ regularLocus R) :
    ∃ h, IsIdempotentElem h ∧ h ∉ p.asIdeal ∧ ∀ j, IsNilpotent j → h * j = 0 := by
  classical
  -- maximal orthogonal family of good idempotents
  let 𝒮 : Set (Set R) := {T | (∀ f ∈ T, Good f) ∧ T.Pairwise fun a b => a * b = 0}
  obtain ⟨T, hTmax⟩ := zorn_subset 𝒮 (fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨fun f hf => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hfs⟩ := Set.mem_sUnion.mp hf
      exact (hc hs).1 f hfs
    · exact (Set.pairwise_sUnion hchain.directedOn).mpr fun s hs => (hc hs).2)
  obtain ⟨hTgood, hTorth⟩ := hTmax.prop
  let φ : R → R := fun f => if hf : Good f then hf.2.2.choose else 0
  have hφ : ∀ f ∈ T, IsNilpotent (φ f) ∧
      ∀ h, IsIdempotentElem h → h * f * φ f = 0 → h * f = 0 := by
    intro f hf
    simp only [φ, dite_eq_left (hTgood f hf)]
    exact (hTgood f hf).2.2.choose_spec
  obtain ⟨js, hjs⟩ := exists_glue T (fun f hf => (hTgood f hf).1) hTorth φ
  -- the nilpotent part of `js`
  obtain ⟨x, n, hn, he, hx⟩ := exists_idem h46 js
  set e := js ^ n * x with he_def
  have hef : ∀ f ∈ T, e * f = 0 := by
    intro f hf
    have hpow : ∀ k : ℕ, js ^ k * f = φ f ^ k * f := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        linear_combination js ^ k * hjs f hf + φ f * ih
    refine eq_zero_of_eq_mul (y := x * φ f ^ n)
      (Commute.isNilpotent_mul_left (Commute.all _ _) ((hφ f hf).1.pow_of_pos hn.ne')) ?_
    calc e * f = e * (e * f) := by rw [← mul_assoc, he.eq]
      _ = x * (js ^ n * f) * e := by rw [he_def]; ring
      _ = x * φ f ^ n * (e * f) := by rw [hpow]; ring
  set ns := js * (1 - e) with hns_def
  have hns : IsNilpotent ns := by
    refine ⟨n, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hns_def, mul_pow, he.one_sub.pow_succ_eq]
    linear_combination (-1 : R) * hx
  have hnsf : ∀ f ∈ T, ns * f = φ f * f := by
    intro f hf
    rw [hns_def, mul_sub, mul_one, sub_mul, mul_assoc js e f, hef f hf, mul_zero, sub_zero,
      hjs f hf]
  -- `ns` dies at the regular point `p`
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
  have hns0 : algebraMap R (Localization.AtPrime p.asIdeal) ns = 0 :=
    (hns.map (algebraMap R _)).eq_zero
  obtain ⟨⟨s, hs⟩, hsns⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ ns).mp hns0
  obtain ⟨h, hh, hhp, hhns⟩ := exists_idem_not_mem h46 (p := p.asIdeal) hs hsns
  refine ⟨h, hh, hhp, fun j hj => ?_⟩
  have hhf : ∀ f ∈ T, h * f = 0 := by
    intro f hf
    refine (hφ f hf).2 h hh ?_
    linear_combination (-h) * hnsf f hf + f * hhns
  by_contra hhj
  obtain ⟨ej, hej, hejj, hejmax⟩ := exists_max_idem h46 j
  set g := h * (1 - ej) with hg_def
  have hg : IsIdempotentElem g := hh.mul hej.one_sub
  have hgj : g * j = h * j := by rw [hg_def]; linear_combination (-h) * hejj
  have hg0 : g ≠ 0 := fun h0 => hhj (by rw [← hgj, h0, zero_mul])
  have hgood : Good g := by
    refine ⟨hg, hg0, j, hj, fun k hk hkgj => ?_⟩
    have h1 := hejmax (k * g) (hk.mul hg) hkgj
    have h2 : ej * (k * g) = 0 := by
      rw [hg_def]; linear_combination (-(k * h)) * hej.eq
    rw [← h1, h2]
  have horth : ∀ f ∈ T, g * f = 0 := by
    intro f hf; rw [hg_def, mul_right_comm, hhf f hf, zero_mul]
  have hgT : g ∉ T := fun hgT => hg0 (by
    have := hhf g hgT
    rwa [hg_def, ← mul_assoc, hh.eq] at this)
  have hins : insert g T ∈ 𝒮 := by
    refine ⟨fun f hf => ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact hgood
      · exact hTgood f hf
    · refine hTorth.insert fun f hf _ => ⟨horth f hf, by rw [mul_comm]; exact horth f hf⟩
  exact hgT (hTmax.2 hins (Set.subset_insert g T) (Set.mem_insert g T))

/-- **Step 4.**  If an idempotent `h ∉ 𝔮` kills the nilradical, `R_𝔮` is a field, hence regular. -/
theorem isRegularLocalRing_of (h46 : P_46 R) {h : R} (hh : ∀ j, IsNilpotent j → h * j = 0)
    (q : Ideal R) [q.IsPrime] (hq : h ∉ q) : IsRegularLocalRing (Localization.AtPrime q) := by
  have hbot : IsLocalRing.maximalIdeal (Localization.AtPrime q) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    rw [RingHom.mem_ker]
    obtain ⟨x, n, hn, he, hx⟩ := exists_idem h46 a
    have heq : a ^ n * x ∈ q := q.mul_mem_right _ (q.pow_mem_of_mem ha n hn)
    have h1e : 1 - a ^ n * x ∉ q := fun h1 =>
      ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using q.add_mem h1 heq))
    have hnil : IsNilpotent ((1 - a ^ n * x) * a) := by
      refine ⟨n, ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [mul_pow, he.one_sub.pow_succ_eq]
      linear_combination (-1 : R) * hx
    have hmem : h * (1 - a ^ n * x) ∈ q.primeCompl := fun hm =>
      (‹q.IsPrime›.mem_or_mem hm).elim hq h1e
    exact (IsLocalization.map_eq_zero_iff q.primeCompl _ a).mpr
      ⟨⟨_, hmem⟩, by rw [mul_assoc]; exact hh _ hnil⟩
  have hfield : IsField (Localization.AtPrime q) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot
  let _ := hfield.toField
  infer_instance

/-- **Commutative ∧ self-injective ∧ π-regular ⟹ J-1** (commutative form). -/
theorem isOpen_regularLocus [Module.Injective R R] (h46 : P_46 R) : IsOpen (regularLocus R) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨h, -, hhp, hh⟩ := exists_idem_ann_nil h46 p hp
  exact ⟨PrimeSpectrum.basicOpen h, fun q hq => isRegularLocalRing_of h46 hh q.asIdeal hq,
    (PrimeSpectrum.basicOpen h).isOpen, hhp⟩

end T100859

variable {R : Type u} [Ring R]

/-- **T_100859** (`T_100859/LOG.yaml`, `0:1 ∧ 2:80 ∧ 0:46 ⟹ 0:141`): *commutative ∧ left
self-injective ∧ π-regular ⟹ J-1.* -/
@[dart_ring_theorem]
theorem T_100859 : P_1 R ∧ P_80.left R ∧ P_46 R → P_141 R := by
  rintro ⟨h1, h80, h46⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Module.Injective R R := h80
  exact ⟨hc, T100859.isOpen_regularLocus h46⟩

end DartLean
