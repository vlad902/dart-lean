module

public import DartLean.Slop.QuasiFrobenius.CogeneratorFiniteSimple
public import DartLean.Slop.RingTheorems.T_86
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.QuasiFrobenius.CountableCogeneratorMax
public import DartLean.Slop.Products.PiContinuous

@[expose] public section

universe u

namespace DartLean

/-! # `T_100808` — orthogonally finite ∧ left cogenerator ⟺ left PF

**Strengthening.**  The entry was proposed as `0:39 ∧ 2:102 ⟹ 0:24` (semilocal,
`T_100808_semilocal`).  The proof gives left PF, which is stronger (left PF ⟹ semiperfect), and
the converse holds (left PF ⟹ left cogenerator ∧ semiperfect ⟹ orthogonally finite), so the rule
is an equivalence.

**Proof.**  Let `R` be a left cogenerator ring.
1. For each maximal left ideal `m`, the injective hull of `R ⧸ m` sits inside `R` as an injective
   left ideal `I_m` with an element `u_m`, `ann u_m = m`, such that `R u_m` is essential in `I_m`
   (`CogenSemilocal.exists_hullData`).
2. *Hulls of pairwise non-isomorphic simples are independent* (`disjoint_D`).  For a sequence of
   such hulls with pairwise non-isomorphic socles let `Dₙ = I₀ + ⋯ + Iₙ₋₁`.  By induction every
   nonzero `x ∈ Dₙ` has a nonzero multiple `r x` with the annihilator of a nonzero element of some
   `R u_k`, `k < n` (`good_D`; the induction step separates two summands with different
   annihilators by an element killing one of them).  A nonzero `x ∈ Iₙ ∩ Dₙ` would then make
   `R ⧸ m_k ≅ R ⧸ m_n`.
3. *An independent sequence of nonzero injective left ideals gives an infinite family of nonzero
   orthogonal idempotents* (`exists_orthogonalIdempotents`).  If `Dₙ = R gₙ` with `gₙ`
   idempotent, the image of `Iₙ` under `x ↦ x (1 - gₙ)` is an injective left ideal, hence `R a`
   for an idempotent `a`, and `eₙ = (1 - gₙ) a` is a nonzero idempotent orthogonal to `gₙ` with
   `R (gₙ + eₙ) = Dₙ₊₁` (`exists_step`).
4. So an orthogonally finite left cogenerator ring has finitely many simple left modules up to
   isomorphism, and is then left PF (`CogenFinite.injective_of_p102_of_finite`: left
   self-injective; plus left Kasch), in particular semilocal.

Steps 1 and 4 are Lam, *Lectures on Modules and Rings*, GTM 189, Theorem (19.25) (8) ⟹ (1)
(mirrored), after B. L. Osofsky, *A generalization of quasi-Frobenius rings*, J. Algebra 4 (1966)
373–387.  The rule itself (orthogonal finiteness in place of finitely many simple classes) is not
stated there, so it is uncited.
-/

namespace CogenOrthFinite

open CogenSemilocal

variable {R : Type u} [Ring R]

/-! ### Step 3: orthogonal idempotents from injective left ideals -/

/-- One step: an injective left ideal `I` meeting `R g` trivially extends `g` orthogonally. -/
theorem exists_step {g : R} (hg : IsIdempotentElem g) {I : Submodule R R}
    (hI : Module.Injective R I) (hdisj : Disjoint I (Ideal.span {g})) :
    ∃ e : R, IsIdempotentElem e ∧ e * g = 0 ∧ g * e = 0 ∧
      Ideal.span {g + e} = Ideal.span {g} ⊔ I ∧ (I ≠ ⊥ → e ≠ 0) := by
  have hgg : g * g = g := hg.eq
  have hspan : ∀ x : R, x * g ∈ Ideal.span {g} := fun x =>
    Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
  let p : I →ₗ[R] R := LinearMap.toSpanSingleton R R (1 - g) ∘ₗ I.subtype
  have hp : ∀ x : I, p x = (x : R) * (1 - g) := fun x => rfl
  have hpinj : Function.Injective p := by
    refine (injective_iff_map_eq_zero p).2 fun x hx => ?_
    rw [hp] at hx
    have hxg : (x : R) = x * g := by
      calc (x : R) = x * g + x * (1 - g) := by noncomm_ring
        _ = x * g := by rw [hx, add_zero]
    have hmem : (x : R) ∈ Ideal.span {g} := hxg ▸ hspan _
    exact Subtype.ext ((Submodule.disjoint_def.1 hdisj) _ x.property hmem)
  set P := LinearMap.range p with hPdef
  have hPinj : Module.Injective R P :=
    injective_of_linearEquiv (LinearEquiv.ofInjective p hpinj) hI
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hPinj
  have h1 : (1 : R) ∈ P ⊔ C := hC.sup_eq_top ▸ trivial
  obtain ⟨a, haP, k, hkC, hak⟩ := Submodule.mem_sup.1 h1
  have hmulA : ∀ x ∈ P, x * a = x := by
    intro x hx
    have hxk : x * k ∈ P := by
      have : x * k = x - x * a := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hak, mul_one]
      rw [this]
      exact P.sub_mem hx (P.smul_mem x haP)
    have h0 : x * k = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ hxk (C.smul_mem x hkC)
    calc x * a = x * a + x * k := by rw [h0, add_zero]
      _ = x := by rw [← mul_add, hak, mul_one]
  have hPg : ∀ x ∈ P, x * g = 0 := by
    rintro _ ⟨y, rfl⟩
    rw [hp]
    calc (y : R) * (1 - g) * g = y * (g - g * g) := by noncomm_ring
      _ = 0 := by rw [hgg, sub_self, mul_zero]
  have hag : a * g = 0 := hPg a haP
  have ha1g : a * (1 - g) = a := by rw [mul_sub, mul_one, hag, sub_zero]
  have haa : a * a = a := hmulA a haP
  set e := (1 - g) * a with he
  have heg : e * g = 0 := by rw [he, mul_assoc, hag, mul_zero]
  have hge : g * e = 0 := by
    rw [he, ← mul_assoc, mul_sub, mul_one, hgg, sub_self, zero_mul]
  have hee : e * e = e := by
    calc e * e = (1 - g) * (a * (1 - g)) * a := by rw [he]; noncomm_ring
      _ = e := by rw [ha1g, mul_assoc, haa]
  refine ⟨e, hee, heg, hge, le_antisymm ?_ ?_, fun hI0 he0 => ?_⟩
  · -- `g + e ∈ R g + I`
    rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨y, hy⟩ := haP
    rw [hp] at hy
    have hey : e = (1 - g) * (y : R) - (1 - g) * y * g := by
      rw [he, ← hy]; noncomm_ring
    have : g + e = ((1 - g) * (y : R)) + (g - (1 - g) * y * g) := by rw [hey]; abel
    rw [SetLike.mem_coe, this, add_comm]
    refine Submodule.add_mem_sup ?_ (I.smul_mem _ y.property)
    have : g - (1 - g) * (y : R) * g = (1 - (1 - g) * y) * g := by noncomm_ring
    rw [this]
    exact hspan _
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨g, by rw [mul_add, hgg, hge, add_zero]⟩
    · intro x hx
      have hxP : x * (1 - g) ∈ P := ⟨⟨x, hx⟩, rfl⟩
      have hxe : x * (1 - g) * e = x * (1 - g) := by
        calc x * (1 - g) * e = x * (1 - g) * (1 - g) * a := by rw [he]; noncomm_ring
          _ = x * (1 - g) * a := by
              have h1g : (1 - g) * (1 - g) = 1 - g := by
                rw [sub_mul, one_mul, mul_sub, mul_one, hgg, sub_self, sub_zero]
              rw [mul_assoc x (1 - g) (1 - g), h1g]
          _ = x * (1 - g) := hmulA _ hxP
      refine Ideal.mem_span_singleton'.mpr ⟨x * g + x * (1 - g) * e, ?_⟩
      calc (x * g + x * (1 - g) * e) * (g + e)
          = x * (g * g) + x * (g * e) + x * (1 - g) * (e * g) + x * (1 - g) * (e * e) := by
            noncomm_ring
        _ = x := by
            rw [hgg, hge, heg, hee, hxe, mul_zero, mul_zero, add_zero, add_zero]; noncomm_ring
  · -- `e = 0` forces `P = 0`
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have hx0 : p ⟨y, hyI⟩ ≠ 0 := fun h => hy0 (congrArg Subtype.val (hpinj (h.trans (map_zero p).symm)))
    have hxP : p ⟨y, hyI⟩ ∈ P := ⟨_, rfl⟩
    have hga : a = g * a := by
      have : (1 - g) * a = 0 := he0
      calc a = (1 - g) * a + g * a := by noncomm_ring
        _ = g * a := by rw [this, zero_add]
    apply hx0
    rw [← hmulA _ hxP, hga, ← mul_assoc, hPg _ hxP, zero_mul]

/-- The partial sums `Dₙ = I₀ + ⋯ + Iₙ₋₁`. -/
def D (I : ℕ → Submodule R R) : ℕ → Submodule R R
  | 0 => ⊥
  | n + 1 => D I n ⊔ I n

/-- Idempotent generators `gₙ` of `Dₙ`, built by `exists_step`. -/
noncomputable def gs (I : ℕ → Submodule R R) (hI : ∀ n, Module.Injective R (I n))
    (hd : ∀ n, Disjoint (I n) (D I n)) :
    (n : ℕ) → {g : R // IsIdempotentElem g ∧ Ideal.span {g} = D I n}
  | 0 => ⟨0, IsIdempotentElem.zero, by simp [D]⟩
  | n + 1 =>
    let p := gs I hI hd n
    have hdisj : Disjoint (I n) (Ideal.span {p.val}) := by rw [p.property.2]; exact hd n
    have hs := (exists_step p.property.1 (hI n) hdisj).choose_spec
    ⟨p.val + (exists_step p.property.1 (hI n) hdisj).choose, by
      obtain ⟨he, heg, hge, -, -⟩ := hs
      change (p.val + _) * (p.val + _) = p.val + _
      rw [add_mul, mul_add, mul_add, p.property.1.eq, he.eq, heg, hge, add_zero, zero_add],
      by rw [hs.2.2.2.1, p.property.2]; rfl⟩

/-- **An independent sequence of nonzero injective left ideals gives an infinite family of nonzero
orthogonal idempotents.** -/
theorem exists_orthogonalIdempotents (I : ℕ → Submodule R R)
    (hI : ∀ n, Module.Injective R (I n)) (hd : ∀ n, Disjoint (I n) (D I n))
    (h0 : ∀ n, I n ≠ ⊥) :
    ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, e n ≠ 0 := by
  set g : ℕ → R := fun n => (gs I hI hd n).val with hgdef
  have hgi : ∀ n, IsIdempotentElem (g n) := fun n => (gs I hI hd n).property.1
  set e : ℕ → R := fun n => g (n + 1) - g n with hedef
  have hstep : ∀ n, IsIdempotentElem (e n) ∧ e n * g n = 0 ∧ g n * e n = 0 ∧ e n ≠ 0 := by
    intro n
    have hdisj : Disjoint (I n) (Ideal.span {(gs I hI hd n).val}) := by
      rw [(gs I hI hd n).property.2]; exact hd n
    obtain ⟨he, heg, hge, -, hne⟩ := (exists_step (gs I hI hd n).property.1 (hI n) hdisj).choose_spec
    have : e n = (exists_step (gs I hI hd n).property.1 (hI n) hdisj).choose := by
      simp only [hedef, hgdef, gs]; abel
    rw [this]
    exact ⟨he, heg, hge, hne (h0 n)⟩
  -- the `gₙ` form a chain of idempotents
  have hchain : ∀ j k, j ≤ k → g k * g j = g j ∧ g j * g k = g j := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨(hgi j).eq, (hgi j).eq⟩
    | succ k hjk ih =>
      have hgk : g (k + 1) = g k + e k := (add_sub_cancel (g k) (g (k + 1))).symm
      obtain ⟨-, hek, hke, -⟩ := hstep k
      refine ⟨?_, ?_⟩
      · rw [hgk, add_mul, ih.1]
        calc g j + e k * g j = g j + e k * (g k * g j) := by rw [ih.1]
          _ = g j := by rw [← mul_assoc, hek, zero_mul, add_zero]
      · rw [hgk, mul_add, ih.2]
        calc g j + g j * e k = g j + (g j * g k) * e k := by rw [ih.2]
          _ = g j := by rw [mul_assoc, hke, mul_zero, add_zero]
  have hlt : ∀ n k, n < k → e k * e n = 0 ∧ e n * e k = 0 := by
    intro n k hnk
    obtain ⟨-, hek, hke, -⟩ := hstep k
    have h1 := hchain (n + 1) k hnk
    have h2 := hchain n k hnk.le
    refine ⟨?_, ?_⟩
    · calc e k * e n = e k * (g k * g (n + 1)) - e k * (g k * g n) := by
            rw [h1.1, h2.1, hedef, mul_sub]
        _ = 0 := by rw [← mul_assoc, ← mul_assoc, hek, zero_mul, zero_mul, sub_self]
    · calc e n * e k = (g (n + 1) * g k) * e k - (g n * g k) * e k := by
            rw [h1.2, h2.2, hedef, sub_mul]
        _ = 0 := by rw [mul_assoc, mul_assoc, hke, mul_zero, mul_zero, sub_self]
  refine ⟨e, ⟨fun n => (hstep n).1, fun i j hij => ?_⟩, fun n => (hstep n).2.2.2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hlt i j h).2
  · exact (hlt j i h).1

/-! ### Step 2: hulls of pairwise non-isomorphic simples are independent -/

/-- `R ⧸ ann z ≅ R z`. -/
noncomputable def quotEquivSpan (z : R) :
    (R ⧸ LinearMap.ker (LinearMap.toSpanSingleton R R z)) ≃ₗ[R] Ideal.span {z} :=
  (LinearMap.quotKerEquivRange _).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R R z).symm)

theorem ker_toSpanSingleton_eq {a b : R} (h : ∀ t, t * a = 0 ↔ t * b = 0) :
    LinearMap.ker (LinearMap.toSpanSingleton R R a) = LinearMap.ker (LinearMap.toSpanSingleton R R b) := by
  ext t
  simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact h t

variable {m : Ideal R} {I : Submodule R R} {f u : R}

theorem nonempty_quot_equiv_of_hullData (hD : HullData m I f u) :
    Nonempty ((R ⧸ m) ≃ₗ[R] Ideal.span {u}) := by
  have hker : m = LinearMap.ker (LinearMap.toSpanSingleton R R u) := by
    ext t
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact (hD.ann t).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (quotEquivSpan u)⟩

theorem span_eq_of_hullData (hD : HullData m I f u) (hm : m.IsMaximal) {z : R}
    (hz : z ∈ Ideal.span {u}) (hz0 : z ≠ 0) : Ideal.span {z} = Ideal.span {u} := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  obtain ⟨p, hp⟩ := hD.exists_eq_mul hm hz0 1
  rw [one_mul] at hp
  exact Ideal.mem_span_singleton'.mpr ⟨p, hp.symm⟩

section Family

variable {m : ℕ → Ideal R} {I : ℕ → Submodule R R} {f u : ℕ → R}

/-- `y` has the annihilator of a nonzero element of some `R u_k`, `k < n`. -/
def Good (u : ℕ → R) (n : ℕ) (y : R) : Prop :=
  ∃ k < n, ∃ w ∈ Ideal.span {u k}, w ≠ 0 ∧ ∀ t, t * y = 0 ↔ t * w = 0

theorem Good.ne_zero {n : ℕ} {y : R} (h : Good u n y) : y ≠ 0 := by
  obtain ⟨k, -, w, -, hw0, hann⟩ := h
  intro hy
  apply hw0
  simpa using (hann 1).1 (by rw [hy, mul_zero])

theorem Good.mono {n n' : ℕ} {y : R} (h : Good u n y) (hn : n ≤ n') : Good u n' y := by
  obtain ⟨k, hk, w, hw, hw0, hann⟩ := h
  exact ⟨k, hk.trans_le hn, w, hw, hw0, hann⟩

theorem Good.of_ann {n : ℕ} {y y' : R} (h : Good u n y) (h' : ∀ t, t * y' = 0 ↔ t * y = 0) :
    Good u n y' := by
  obtain ⟨k, hk, w, hw, hw0, hann⟩ := h
  exact ⟨k, hk, w, hw, hw0, fun t => (h' t).trans (hann t)⟩

theorem Good.mul {n : ℕ} {y : R} (h : Good u n y) {t : R} (ht : t * y ≠ 0) :
    Good u n (t * y) := by
  obtain ⟨k, hk, w, hw, hw0, hann⟩ := h
  refine ⟨k, hk, t * w, (Ideal.span {u k}).smul_mem t hw, fun h0 => ht ((hann t).2 h0),
    fun s => ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact hann (s * t)

theorem good_of_mem {n k : ℕ} (hk : k < n) {z : R} (hz : z ∈ Ideal.span {u k}) (hz0 : z ≠ 0) :
    Good u n z :=
  ⟨k, hk, z, hz, hz0, fun _ => Iff.rfl⟩

variable (hm : ∀ n, (m n).IsMaximal) (hD : ∀ n, HullData (m n) (I n) (f n) (u n))
  (hcls : ∀ i j, Nonempty ((R ⧸ m i) ≃ₗ[R] (R ⧸ m j)) → i = j)
include hm hD hcls

/-- If every nonzero element of `Dₙ` has a good multiple, `Iₙ ∩ Dₙ = 0`. -/
theorem disjoint_of_good {n : ℕ} (hQ : ∀ x ∈ D I n, x ≠ 0 → ∃ r, Good u n (r * x)) :
    Disjoint (I n) (D I n) := by
  rw [Submodule.disjoint_def]
  intro x hxI hxD
  by_contra hx0
  obtain ⟨r, hr⟩ := hQ x hxD hx0
  have hy0 := hr.ne_zero
  obtain ⟨k, hk, w, hw, hw0, hann⟩ := hr
  obtain ⟨r', s', hr'0, hr's⟩ := (hD n).ess _ ((I n).smul_mem r hxI) hy0
  -- `z₁ = r' w ∈ R u_k` and `z₂ = r' r x ∈ R u_n` have the same annihilator
  have hann' : ∀ t, t * (r' * w) = 0 ↔ t * (r' * (r * x)) = 0 := fun t => by
    rw [← mul_assoc, ← mul_assoc]; exact (hann (t * r')).symm
  have hz10 : r' * w ≠ 0 := fun h0 => hr'0 ((hann' 1).1 (by rw [h0, mul_zero]) |>.symm ▸
    (one_mul _).symm)
  have hz1 : r' * w ∈ Ideal.span {u k} := (Ideal.span {u k}).smul_mem r' hw
  have hz2 : r' * (r * x) ∈ Ideal.span {u n} := hr's ▸ Ideal.mem_span_singleton'.mpr ⟨s', rfl⟩
  obtain ⟨e1⟩ := nonempty_quot_equiv_of_hullData (hD k)
  obtain ⟨e2⟩ := DartLean.PiCont.spanEquiv_of_ann_eq hann'
  obtain ⟨e3⟩ := nonempty_quot_equiv_of_hullData (hD n)
  have hkn := hcls k n ⟨e1.trans ((LinearEquiv.ofEq _ _ (span_eq_of_hullData (hD k) (hm k) hz1 hz10).symm).trans
    (e2.trans ((LinearEquiv.ofEq _ _ (span_eq_of_hullData (hD n) (hm n) hz2 hr'0)).trans e3.symm)))⟩
  exact (ne_of_lt hk) hkn

/-- **Every nonzero element of `Dₙ` has a good multiple.** -/
theorem good_D : ∀ n, ∀ x ∈ D I n, x ≠ 0 → ∃ r, Good u n (r * x)
  | 0, x, hx, hx0 => absurd ((Submodule.mem_bot R).mp hx) hx0
  | n + 1, x, hx, hx0 => by
    have ih := good_D n
    have hdisj := disjoint_of_good hm hD hcls ih
    obtain ⟨d, hd, i, hi, rfl⟩ := Submodule.mem_sup.mp hx
    by_cases hi0 : i = 0
    · subst hi0
      rw [add_zero] at hx0 ⊢
      obtain ⟨r, hr⟩ := ih d hd hx0
      exact ⟨r, hr.mono n.le_succ⟩
    obtain ⟨r1, s1, hr10, hr1s⟩ := (hD n).ess i hi hi0
    have hb1 : r1 * i ∈ Ideal.span {u n} := hr1s ▸ Ideal.mem_span_singleton'.mpr ⟨s1, rfl⟩
    by_cases hd0 : r1 * d = 0
    · refine ⟨r1, ?_⟩
      rw [mul_add, hd0, zero_add]
      exact good_of_mem n.lt_succ_self hb1 hr10
    obtain ⟨r2, hr2⟩ := ih (r1 * d) ((D I n).smul_mem r1 hd) hd0
    set a := r2 * (r1 * d) with ha
    set b := r2 * (r1 * i) with hb
    have haD : a ∈ D I n := (D I n).smul_mem _ ((D I n).smul_mem r1 hd)
    have hbI : b ∈ I n := (I n).smul_mem _ ((I n).smul_mem r1 hi)
    have hbS : b ∈ Ideal.span {u n} := (Ideal.span {u n}).smul_mem r2 hb1
    have hxy : r2 * r1 * (d + i) = a + b := by rw [ha, hb]; noncomm_ring
    have hmeet : ∀ t, t * a + t * b = 0 → t * a = 0 := by
      intro t h
      have h1 : t * a = -(t * b) := eq_neg_of_add_eq_zero_left h
      exact (Submodule.disjoint_def.1 hdisj) _
        (h1 ▸ (I n).neg_mem ((I n).smul_mem t hbI)) ((D I n).smul_mem t haD)
    by_cases hb0 : b = 0
    · refine ⟨r2 * r1, ?_⟩
      rw [hxy, hb0, add_zero]
      exact hr2.mono n.le_succ
    by_cases hab : ∀ t, t * a = 0 ↔ t * b = 0
    · refine ⟨r2 * r1, ?_⟩
      rw [hxy]
      refine (hr2.mono n.le_succ).of_ann fun t => ⟨fun h => ?_, fun h => ?_⟩
      · rw [mul_add] at h; exact hmeet t h
      · rw [mul_add, h, (hab t).1 h, add_zero]
    push Not at hab
    obtain ⟨t, ht⟩ := hab
    rcases ht with ⟨hta, htb⟩ | ⟨hta, htb⟩
    · refine ⟨t * (r2 * r1), ?_⟩
      rw [mul_assoc, hxy, mul_add, hta, zero_add]
      exact good_of_mem n.lt_succ_self ((Ideal.span {u n}).smul_mem t hbS) htb
    · refine ⟨t * (r2 * r1), ?_⟩
      rw [mul_assoc, hxy, mul_add, htb, add_zero]
      exact (hr2.mul hta).mono n.le_succ

theorem disjoint_D (n : ℕ) : Disjoint (I n) (D I n) :=
  disjoint_of_good hm hD hcls (good_D hm hD hcls n)

end Family

/-! ### Step 4 -/

/-- **An orthogonally finite left cogenerator ring has finitely many simple left modules** up to
isomorphism. -/
theorem finite_simpleClass_of_p39_of_p102 (h39 : P_39 R) (hcog : P_102.{u}.left R) :
    Finite (SimpleClass R) := by
  by_contra hfin
  have : Infinite (SimpleClass R) := not_finite_iff_infinite.mp hfin
  let c : ℕ ↪ SimpleClass R := Infinite.natEmbedding _
  have hm : ∀ n, (c n).rep.IsMaximal := fun n => (c n).rep_isMaximal
  choose I f u hD using fun n => exists_hullData hcog (hm n)
  have hcls : ∀ i j, Nonempty ((R ⧸ (c i).rep) ≃ₗ[R] (R ⧸ (c j).rep)) → i = j := by
    intro i j hij
    apply c.injective
    rw [← SimpleClass.mk_rep (c i), ← SimpleClass.mk_rep (c j)]
    exact SimpleClass.mk_eq_mk.mpr hij
  have h0 : ∀ n, I n ≠ ⊥ := fun n hbot =>
    DartLean.CogenSemilocal.HullData.u_ne_zero (hD n) (hm n) (by simpa [hbot] using (hD n).u_mem)
  exact h39 (exists_orthogonalIdempotents I (fun n => (hD n).injective)
    (disjoint_D hm hD hcls) h0)

/-- A left cogenerator ring with finitely many simple left modules is left PF
(Lam, *Lectures on Modules and Rings*, (19.25) (8) ⟹ (1), mirrored). -/
theorem p78_left_of_p102_of_finite (hcog : P_102.{u}.left R) [Finite (SimpleClass R)] :
    P_78.left R :=
  p78_left_iff_injective_and_kasch.2
    ⟨CogenFinite.injective_of_p102_of_finite hcog, p81_left_of_p102 hcog⟩

end CogenOrthFinite

variable {R : Type u} [Ring R]

open CogenOrthFinite in
/-- **T_100808** (matching `T_100808/LOG.yaml`, side codes `0:39 ∧ 2:102 ⟺ 2:78`): *a ring is
orthogonally finite and a left cogenerator ring iff it is left PF.* -/
@[dart_ring_theorem]
theorem T_100808 : P_39 R ∧ P_102.{u}.left R ↔ P_78.left R := by
  constructor
  · rintro ⟨h39, hcog⟩
    have := finite_simpleClass_of_p39_of_p102 h39 hcog
    exact p78_left_of_p102_of_finite hcog
  · intro h
    exact ⟨orthogonallyFinite_of_isArtinianRing_quotient (T_86.mp h).2.2,
      (CogenFinite.p78_left_iff_p102_and_p110.mp h).1⟩

/-- **T_100808, as proposed** (`0:39 ∧ 2:102 ⟹ 0:24`): *orthogonally finite ∧ left cogenerator ⟹
semilocal.* -/
theorem T_100808_semilocal : P_39 R ∧ P_102.{u}.left R → P_24 R := fun h =>
  (T_86.mp (T_100808.mp h)).2.2

/-- **T_100808, mirror** (side codes `0:39 ∧ 3:102 ⟺ 3:78`): `T_100808` at `Rᵐᵒᵖ`. -/
theorem T_100808_right : P_39 R ∧ P_102.{u}.right R ↔ P_78.right R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_39]
  exact T_100808 (R := Rᵐᵒᵖ)

end DartLean
