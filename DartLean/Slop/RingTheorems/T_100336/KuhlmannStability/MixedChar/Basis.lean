module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.ResidueFunctionField
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Coefficients
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Generator
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Normalize

@[expose] public section

/-!
# The lifted Frobenius-closed basis (Kuhlmann 2010, Lemma 4.11)

Construction of `MixedData` (`exists_mixedData`): with the discrete coefficient field `K₀ ⊆ K`
(`exists_discrCoeffField`), the residue generator `y` over `F = K₀(x)`
(`exists_residue_generator'`) and `F₀ = F(y)` (discrete, `isDiscr_adjoin_of_monic`, with all
residues), take a Frobenius-closed basis `B̄` of `κ = k̄(x̄, ȳ)` over `k̄`
(`exists_frobeniusClosed_basis'`) and lift each
non-`p`-th power `c ∈ B̄` to `ℓ(c) ∈ F₀ ∩ O`; `B = {1} ∪ {ℓ(c) ^ (p ^ n)}`.  The residue map is a
bijection `B → B̄` compatible with `p`-th powers, which gives residual independence, the residue
form of Lemma 4.8 b) (via `mem_pow_of_sum_eq_pow`) and a height.  Density of the `K`-span of
`B`: `p`-adic expansion in the discrete `F₀` (`span_{K₀} B` is dense in `F₀`), then `K[F₀]` is
dense in `N` (Kuhlmann 2010, Lemma 4.9, as in equal characteristic via `denseSubfield`).
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section ResN

variable {N : Type*} [Field N] (O : ValuationSubring N)

/-- The residue of an element of `N` (`0` outside `O`). -/
noncomputable def resN (z : N) : ResidueField O :=
  open Classical in if h : z ∈ O then residue O ⟨z, h⟩ else 0

variable {O}

theorem resN_of_mem {z : N} (h : z ∈ O) : resN O z = residue O ⟨z, h⟩ := dite_eq_left h

theorem resN_add {x y : N} (hx : x ∈ O) (hy : y ∈ O) :
    resN O (x + y) = resN O x + resN O y := by
  rw [resN_of_mem hx, resN_of_mem hy, resN_of_mem (O.add_mem _ _ hx hy), ← map_add]; rfl

theorem resN_mul {x y : N} (hx : x ∈ O) (hy : y ∈ O) :
    resN O (x * y) = resN O x * resN O y := by
  rw [resN_of_mem hx, resN_of_mem hy, resN_of_mem (O.mul_mem _ _ hx hy), ← map_mul]; rfl

theorem resN_pow {x : N} (hx : x ∈ O) (n : ℕ) : resN O (x ^ n) = resN O x ^ n := by
  rw [resN_of_mem hx, resN_of_mem (O.pow_mem hx n), ← map_pow]; rfl

theorem resN_one : resN O (1 : N) = 1 := by
  rw [resN_of_mem O.one_mem, ← map_one (residue O)]; rfl

theorem resN_sum {ι : Type*} (s : Finset ι) (f : ι → N) (hf : ∀ i ∈ s, f i ∈ O) :
    resN O (∑ i ∈ s, f i) = ∑ i ∈ s, resN O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, resN_of_mem O.zero_mem,
      ← map_zero (residue O)]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      resN_add (hf a (Finset.mem_insert_self a s))
        (Subring.sum_mem O.toSubring fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem resN_eq_zero_iff {z : N} (h : z ∈ O) : resN O z = 0 ↔ O.valuation z < 1 := by
  rw [resN_of_mem h, residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem resN_eq_resN_iff {x y : N} (hx : x ∈ O) (hy : y ∈ O) :
    resN O x = resN O y ↔ O.valuation (x - y) < 1 := by
  have hneg : resN O (-y) = -resN O y := by
    rw [resN_of_mem hy, resN_of_mem (O.neg_mem _ hy), ← map_neg]; rfl
  rw [← sub_eq_zero, ← resN_eq_zero_iff (O.sub_mem hx hy), sub_eq_add_neg x y,
    resN_add hx (O.neg_mem _ hy), hneg, sub_eq_add_neg]

theorem resN_surjective (β : ResidueField O) : ∃ z ∈ O, resN O z = β := by
  obtain ⟨z, rfl⟩ := residue_surjective β
  exact ⟨z, z.property, resN_of_mem z.property⟩

end ResN

section FrobeniusUnique

variable {κ : Type*} [Field κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

theorem eq_of_pow_pow_eq {x y : κ} {n : ℕ} (h : x ^ p ^ n = y ^ p ^ n) : x = y :=
  (iterateFrobenius κ p n).injective h

/-- Uniqueness of the representation `c ^ p ^ n`, `c` not a `p`-th power. -/
theorem eq_and_eq_of_pow_pow_eq {c c' : κ} (hc : ∀ y : κ, y ^ p ≠ c)
    (hc' : ∀ y : κ, y ^ p ≠ c') {n n' : ℕ} (h : c ^ p ^ n = c' ^ p ^ n') : c = c' ∧ n = n' := by
  wlog hle : n ≤ n' generalizing c c' n n'
  · obtain ⟨h1, h2⟩ := this hc' hc h.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_comm, pow_mul] at h
  have hcc := eq_of_pow_pow_eq p h
  rcases k with _ | k
  · rw [pow_zero, pow_one] at hcc; exact ⟨hcc, rfl⟩
  · exfalso
    exact hc (c' ^ p ^ k) (by rw [hcc, ← pow_mul, ← pow_succ])

theorem pow_pow_ne_one {c : κ} (hc : ∀ y : κ, y ^ p ≠ c) (n : ℕ) : c ^ p ^ n ≠ 1 := by
  intro h
  rw [← one_pow (p ^ n)] at h
  exact hc 1 (by rw [one_pow, eq_of_pow_pow_eq p h])

end FrobeniusUnique

section Construction

variable (K : Type u) {N : Type u} [Field K] [IsAlgClosed K] [Field N] [CharZero N] [Algebra K N]
  {O : ValuationSubring N} (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField O) p]

/-- The evaluation `d ↦ Σ d_b b` as an additive homomorphism. -/
noncomputable def evMHom (B : Set N) : (B →₀ K) →+ N where
  toFun := evM B
  map_zero' := evM_zero B
  map_add' := evM_add B

/-- **Kuhlmann 2010, Lemma 4.11** (residue-transcendental, mixed characteristic): an
inertially generated `N` has a lifted Frobenius-closed basis. -/
theorem exists_mixedData (hN : IsInertiallyGenerated K N O) : ∃ B : Set N, MixedData K O p B := by
  classical
  obtain ⟨K₀, hK₀R, hK₀, hK₀lift⟩ := exists_discrCoeffField O p K
  obtain ⟨x, N₀, hx, hxN₀, hdense', y, μ, hyO, hμm, hμcoef, hyroot, hyres, hlift, hspan⟩ :=
    exists_residue_generator' hN hK₀R hK₀lift
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.gauss.complete
  have hϖv : O.valuation ϖ < 1 := by
    have h1 := (O.valuation_le_one_iff ϖ).2 D.mem
    refine lt_of_le_of_ne h1 fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  have hp0 : (p : N) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hvp0 : O.valuation (p : N) ≠ 0 := (_root_.map_ne_zero _).2 hp0
  have hvp1 : O.valuation (p : N) < 1 := by
    have hpO : ((p : O) : N) = (p : N) := by push_cast; rfl
    rw [← hpO, ← O.valuation_lt_one_iff, ← residue_eq_zero_iff, map_natCast,
      CharP.cast_eq_zero]
  let F := (IntermediateField.adjoin K₀ {x}).toSubfield
  have hF : IsDiscr O p (F : Set N) := isDiscr_adjoin_gauss O p K hK₀R hK₀ hx
  let F₀ := (IntermediateField.adjoin F {y}).toSubfield
  have hF₀ : IsDiscr O p (F₀ : Set N) := isDiscr_adjoin_of_monic hF hyO hμm hyroot hyres
  have hFF₀ : ∀ z ∈ F, z ∈ F₀ := fun z hz =>
    (IntermediateField.adjoin F {y}).algebraMap_mem (⟨z, hz⟩ : F)
  have hK₀F₀ : ∀ z ∈ K₀, z ∈ F₀ := fun z hz =>
    hFF₀ z ((IntermediateField.adjoin K₀ {x}).algebraMap_mem (⟨z, hz⟩ : K₀))
  have hxF₀ : x ∈ F₀ := hFF₀ x (IntermediateField.mem_adjoin_simple_self K₀ x)
  have hyF₀ : y ∈ F₀ := IntermediateField.mem_adjoin_simple_self F y
  -- residues of `F₀ ∩ O` cover `κ`
  have hres : ∀ β : ResidueField O, ∃ ℓ, ℓ ∈ F₀ ∧ ℓ ∈ O ∧ resN O ℓ = β := by
    intro β
    obtain ⟨z, hz, rfl⟩ := resN_surjective β
    obtain ⟨a, ha, hlt⟩ := hlift z hz
    have hsO : (∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) ∈ O :=
      Subring.sum_mem O.toSubring fun i _ => O.mul_mem _ _ (ha i).2 (O.pow_mem hyO _)
    refine ⟨_, F₀.sum_mem fun i _ => F₀.mul_mem (hFF₀ _ (ha i).1) (F₀.pow_mem hyF₀ _), hsO,
      ((resN_eq_resN_iff hz hsO).2 hlt).symm⟩
  choose lift hliftF₀ hliftO hliftres using hres
  -- the residue function field and its Frobenius-closed basis
  have hfun := isFunctionFieldOneVar_residueField hK₀R hx hyO hμm hμcoef hyroot hlift
  have : IsAlgClosed (resSubfield K O) := isAlgClosed_resSubfield
  obtain ⟨Bb, hBb1, hBbp, hBbli, hBbspan, hBbroot⟩ :=
    exists_frobeniusClosed_basis' (resSubfield K O) (ResidueField O) p hfun
  have hBbpow : ∀ c ∈ Bb, ∀ n : ℕ, c ^ p ^ n ∈ Bb := by
    intro c hc n
    induction n with
    | zero => simpa using hc
    | succ n ih => rw [pow_succ, pow_mul]; exact hBbp _ ih
  set Bb₀ : Set (ResidueField O) := {c | c ∈ Bb ∧ ∀ y : ResidueField O, y ^ p ≠ c}
  set B : Set N := {z | z = 1 ∨ ∃ c ∈ Bb₀, ∃ n : ℕ, z = lift c ^ p ^ n} with hBdef
  have hBO : ∀ b ∈ B, b ∈ O ∧ b ∈ F₀ := by
    rintro b (rfl | ⟨c, -, n, rfl⟩)
    · exact ⟨O.one_mem, F₀.one_mem⟩
    · exact ⟨O.pow_mem (hliftO c) _, F₀.pow_mem (hliftF₀ c) _⟩
  have hresl : ∀ c n, resN O (lift c ^ p ^ n) = c ^ p ^ n := fun c n => by
    rw [resN_pow (hliftO c), hliftres]
  have hBres : ∀ b ∈ B, resN O b ∈ Bb := by
    rintro b (rfl | ⟨c, hc, n, rfl⟩)
    · rw [resN_one]; exact hBb1
    · rw [hresl]; exact hBbpow c hc.1 n
  have hBinj : ∀ b ∈ B, ∀ b' ∈ B, resN O b = resN O b' → b = b' := by
    rintro b (rfl | ⟨c, hc, n, rfl⟩) b' (rfl | ⟨c', hc', n', rfl⟩) h
    · rfl
    · rw [resN_one, hresl] at h; exact absurd h.symm (pow_pow_ne_one p hc'.2 n')
    · rw [resN_one, hresl] at h; exact absurd h (pow_pow_ne_one p hc.2 n)
    · rw [hresl, hresl] at h
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pow_pow_eq p hc.2 hc'.2 h
      rfl
  have hBsurj : ∀ β ∈ Bb, ∃ b ∈ B, resN O b = β := by
    intro β hβ
    by_cases hβ1 : β = 1
    · exact ⟨1, Or.inl rfl, by rw [resN_one, hβ1]⟩
    obtain ⟨c, hcB, hcp, n, rfl⟩ := hBbroot β hβ hβ1
    exact ⟨lift c ^ p ^ n, Or.inr ⟨c, ⟨hcB, hcp⟩, n, rfl⟩, hresl c n⟩
  have hBpow : ∀ b ∈ B, b ^ p ∈ B := by
    rintro b (rfl | ⟨c, hc, n, rfl⟩)
    · exact Or.inl (one_pow p)
    · exact Or.inr ⟨c, hc, n + 1, by rw [← pow_mul, ← pow_succ]⟩
  -- the residue map `B → B̄`
  let f : B → Bb := fun b => ⟨resN O b, hBres b b.property⟩
  have hfinj : Function.Injective f := fun b b' h =>
    Subtype.ext (hBinj b b.property b' b'.property (congrArg Subtype.val h))
  have hli : LinearIndependent (resSubfield K O) (fun b : B => resN O (b : N)) :=
    hBbli.comp f hfinj
  have hcoefmem : ∀ a : N, a ∈ (algebraMap K N).fieldRange → a ∈ O →
      resN O a ∈ resSubfield K O := by
    intro a ha haO
    rw [resN_of_mem haO]
    exact residue_mem_resSubfield' ha haO
  refine ⟨B, ⟨fun b hb => (hBO b hb).1, Or.inl rfl, hBpow, ?_, ?_, ?_, ?_⟩⟩
  · -- residual independence
    intro s a ha hlt i hi
    have haO : ∀ i ∈ s, a i ∈ O := fun i hi => (O.valuation_le_one_iff _).1 (ha i hi).2
    let g : B → resSubfield K O := fun i =>
      if h : a i ∈ (algebraMap K N).fieldRange ∧ a i ∈ O then ⟨_, hcoefmem _ h.1 h.2⟩ else 0
    have hg : ∀ i ∈ s, (g i : ResidueField O) = resN O (a i) := by
      intro i hi
      simp only [g, dite_eq_left (And.intro (ha i hi).1 (haO i hi))]
    have hsum : ∑ i ∈ s, g i • resN O (i : N) = 0 := by
      have h0 := (resN_eq_zero_iff (Subring.sum_mem O.toSubring fun i hi =>
        O.mul_mem _ _ (haO i hi) (hBO _ i.property).1)).2 hlt
      rw [resN_sum _ _ fun i hi => O.mul_mem _ _ (haO i hi) (hBO _ i.property).1] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Subfield.smul_def, smul_eq_mul, hg i hi, resN_mul (haO i hi) (hBO _ i.property).1]
    have := linearIndependent_iff'.1 hli s g hsum i hi
    rw [← resN_eq_zero_iff (haO i hi), ← hg i hi, this]
    rfl
  · -- the residue form of Lemma 4.8 b)
    intro d hle ⟨j, hj, hjv, hjp⟩ z hz hlt
    have hdO : ∀ b, algebraMap K N (d b) ∈ O := fun b => (O.valuation_le_one_iff _).1 (hle b)
    have hevO : evM B d ∈ O := Subring.sum_mem O.toSubring fun b _ =>
      O.mul_mem _ _ (hdO b) (hBO _ b.property).1
    have hres1 : resN O z ^ p = ∑ b ∈ d.support, resN O (algebraMap K N (d b)) * resN O b := by
      rw [← resN_pow hz, (resN_eq_resN_iff (O.pow_mem hz p) hevO).2 hlt, evM_eq_sum,
        resN_sum _ _ fun b _ => O.mul_mem _ _ (hdO b) (hBO _ b.property).1]
      exact Finset.sum_congr rfl fun b _ => resN_mul (hdO b) (hBO _ b.property).1
    let gco : B → resSubfield K O := fun b => ⟨_, hcoefmem _ ⟨d b, rfl⟩ (hdO b)⟩
    set t := d.support.filter fun b => resN O (algebraMap K N (d b)) ≠ 0
    set c : Bb → resSubfield K O := Function.extend f gco 0
    have hcf : ∀ b, c (f b) = gco b := fun b => hfinj.extend_apply _ _ _
    have hsum : ∑ β ∈ t.image f, c β • (β : ResidueField O) = resN O z ^ p := by
      rw [Finset.sum_image fun b _ b' _ h => hfinj h, hres1]
      have hfilt : ∑ b ∈ d.support, resN O (algebraMap K N (d b)) * resN O (b : N) =
          ∑ b ∈ t, resN O (algebraMap K N (d b)) * resN O (b : N) :=
        (Finset.sum_filter_of_ne (p := fun b => resN O (algebraMap K N (d b)) ≠ 0)
          fun b _ h h0 => h (by rw [h0, zero_mul])).symm
      rw [hfilt]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcf, Subfield.smul_def, smul_eq_mul]
    have hjt : j ∈ t := by
      refine Finset.mem_filter.2 ⟨hj, ?_⟩
      rw [Ne, resN_eq_zero_iff (hdO j), hjv]
      exact lt_irrefl _
    obtain ⟨b', hb', hjb'⟩ := mem_pow_of_sum_eq_pow (resSubfield K O) (ResidueField O) p Bb hBbp
      hBbli hBbspan (t.image f) c (by
        intro β hβ
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hβ
        rw [hcf]
        intro h0
        exact (Finset.mem_filter.1 hb).2 (congrArg Subtype.val h0))
      _ hsum (f j) (Finset.mem_image_of_mem f hjt)
    obtain ⟨c₁, hc₁B, hc₁⟩ := hBsurj b' hb'
    refine hjp c₁ hc₁B (hBinj _ (hBpow _ hc₁B) _ j.property ?_)
    rw [resN_pow (hBO _ hc₁B).1, hc₁]
    exact hjb'.symm
  · -- density: coefficients from `K₀`
    have hcoefK : ∀ r : resSubfield K O, ∃ c₀ : K, algebraMap K N c₀ ∈ K₀ ∧
        algebraMap K N c₀ ∈ O ∧ resN O (algebraMap K N c₀) = r := by
      rintro ⟨r, c, hc, rfl⟩
      obtain ⟨d, hdK₀, hd⟩ := hK₀lift c ((O.valuation_le_one_iff _).2 hc)
      obtain ⟨c₀, rfl⟩ := hK₀R hdK₀
      have hdO : algebraMap K N c₀ ∈ O := by
        have : algebraMap K N c₀ =
            algebraMap K N c - (algebraMap K N c - algebraMap K N c₀) := by ring
        rw [this]; exact O.sub_mem hc ((O.valuation_le_one_iff _).1 hd.le)
      refine ⟨c₀, hdK₀, hdO, ?_⟩
      rw [(resN_eq_resN_iff hdO hc).2 (by rw [← Valuation.map_neg, neg_sub]; exact hd),
        resN_of_mem hc]
    choose coefK hcoefK₀ hcoefKO hcoefKres using hcoefK
    have hBsurj' : ∀ β : Bb, ∃ b : B, resN O (b : N) = β := fun β => by
      obtain ⟨b, hb, h⟩ := hBsurj β β.property; exact ⟨⟨b, hb⟩, h⟩
    choose bB hbB using hBsurj'
    let bs : Module.Basis Bb (resSubfield K O) (ResidueField O) :=
      Module.Basis.mk hBbli (by rw [Subtype.range_coe, hBbspan])
    have hbs : ∀ i, bs i = (i : ResidueField O) := fun i => Module.Basis.mk_apply _ _ _
    -- one step of the `p`-adic expansion
    have hstep : ∀ z ∈ F₀, z ∈ O → ∃ d : B →₀ K, evM B d ∈ F₀ ∧ evM B d ∈ O ∧
        O.valuation (z - evM B d) < 1 := by
      intro z hzF hzO
      set e := bs.repr (resN O z)
      set w := ∑ β ∈ e.support, algebraMap K N (coefK (e β)) * ((bB β : B) : N)
      have hw : evM B (∑ β ∈ e.support, Finsupp.single (bB β) (coefK (e β))) = w := by
        rw [evM_sum]; exact Finset.sum_congr rfl fun β _ => evM_single _ _ _
      have hwO : w ∈ O := Subring.sum_mem O.toSubring fun β _ =>
        O.mul_mem _ _ (hcoefKO _) (hBO _ (bB β).property).1
      have hwF : w ∈ F₀ := F₀.sum_mem fun β _ =>
        F₀.mul_mem (hK₀F₀ _ (hcoefK₀ _)) (hBO _ (bB β).property).2
      refine ⟨_, hw ▸ hwF, hw ▸ hwO, ?_⟩
      rw [hw, ← resN_eq_resN_iff hzO hwO]
      rw [resN_sum _ _ fun β _ => O.mul_mem _ _ (hcoefKO _) (hBO _ (bB β).property).1]
      conv_lhs => rw [← bs.linearCombination_repr (resN O z), Finsupp.linearCombination_apply,
        Finsupp.sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [resN_mul (hcoefKO _) (hBO _ (bB β).property).1, hcoefKres, hbB, hbs, Subfield.smul_def,
        smul_eq_mul]
    have hexp : ∀ M : ℕ, ∀ z ∈ F₀, z ∈ O → ∃ d : B →₀ K,
        O.valuation (z - evM B d) ≤ O.valuation (p : N) ^ M := by
      intro M
      induction M with
      | zero =>
        intro z _ hzO
        exact ⟨0, by rw [evM_zero, sub_zero, pow_zero]; exact (O.valuation_le_one_iff _).2 hzO⟩
      | succ M ih =>
        intro z hzF hzO
        obtain ⟨d₁, hd₁F, -, hd₁⟩ := hstep z hzF hzO
        have hle : O.valuation (z - evM B d₁) ≤ O.valuation (p : N) :=
          hF₀.le_of_lt_one (F₀.sub_mem hzF hd₁F) hd₁ hvp1.le
        set z' := (z - evM B d₁) / p
        have hz'F : z' ∈ F₀ := F₀.div_mem (F₀.sub_mem hzF hd₁F) (natCast_mem F₀ p)
        have hz'O : z' ∈ O := by
          rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hvp0)]; exact hle
        obtain ⟨d', hd'⟩ := ih z' hz'F hz'O
        refine ⟨d₁ + (p : K) • d', ?_⟩
        have : z - evM B (d₁ + (p : K) • d') = (p : N) * (z' - evM B d') := by
          rw [evM_add, evM_smul, map_natCast]; simp only [z']; field_simp; ring
        rw [this, map_mul]
        calc O.valuation (p : N) * O.valuation (z' - evM B d') ≤
              O.valuation (p : N) * O.valuation (p : N) ^ M := mul_le_mul_right hd' _
          _ = _ := by rw [pow_succ, mul_comm]
    set T := (evMHom K B).range
    have hTset : ∀ d, evM B d ∈ T := fun d => ⟨d, rfl⟩
    have hDF₀ : ∀ z ∈ F₀, IsDenseIn O (T : Set N) z := by
      intro z hzF ε hε
      by_cases hz0 : z = 0
      · exact ⟨0, T.zero_mem, by rw [hz0, sub_zero, map_zero]; exact zero_le⟩
      obtain ⟨n, hn⟩ := hF₀ z hzF hz0
      set w := z * (p : N) ^ (-n)
      have hwF : w ∈ F₀ := F₀.mul_mem hzF (zpow_mem (natCast_mem F₀ p) _)
      have hwO : w ∈ O := by
        rw [← O.valuation_le_one_iff, map_mul, map_zpow₀, hn, ← zpow_add₀ hvp0, add_neg_cancel,
          zpow_zero]
      obtain ⟨M, hM⟩ := D.exists_pow_le hvp1 (mul_ne_zero hε (zpow_ne_zero (-n) hp0))
      obtain ⟨d, hd⟩ := hexp M w hwF hwO
      refine ⟨evM B (((p : K) ^ n) • d), hTset _, ?_⟩
      have hpw : (p : N) ^ n * w = z := by
        simp only [w]
        rw [mul_comm z, ← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
      have : z - evM B (((p : K) ^ n) • d) = (p : N) ^ n * (w - evM B d) := by
        rw [evM_smul, map_zpow₀, map_natCast, mul_sub, hpw]
      rw [this, map_mul]
      calc O.valuation ((p : N) ^ n) * O.valuation (w - evM B d) ≤
            O.valuation ((p : N) ^ n) * O.valuation (ε * (p : N) ^ (-n)) :=
            mul_le_mul_right (hd.trans hM) _
        _ = O.valuation ε := by
            rw [← map_mul, mul_comm ε, ← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero,
              one_mul]
    have hsmulDense : ∀ (k : K) (z : N), IsDenseIn O (T : Set N) z →
        IsDenseIn O (T : Set N) (algebraMap K N k * z) := by
      intro k z hz ε hε
      by_cases hk : algebraMap K N k = 0
      · exact ⟨0, T.zero_mem, by rw [hk, zero_mul, sub_zero, map_zero]; exact zero_le⟩
      obtain ⟨r, hrT, hr⟩ := hz (ε / algebraMap K N k) (div_ne_zero hε hk)
      obtain ⟨d, rfl⟩ := hrT
      refine ⟨evM B (k • d), hTset _, ?_⟩
      change O.valuation (z - evM B d) ≤ _ at hr
      rw [evM_smul, ← mul_sub, map_mul]
      calc _ ≤ O.valuation (algebraMap K N k) * O.valuation (ε / algebraMap K N k) :=
            mul_le_mul_right hr _
        _ = O.valuation ε := by rw [← map_mul, mul_div_cancel₀ _ hk]
    have hspanD : ∀ r ∈ Submodule.span K (F₀ : Set N), IsDenseIn O (T : Set N) r := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem z hz => exact hDF₀ z hz
      | zero => exact isDenseIn_of_mem T.zero_mem
      | add a b _ _ ha hb => exact IsDenseIn.add ha hb
      | smul k a _ ha => rw [Algebra.smul_def]; exact hsmulDense k a ha
    have hadj : ∀ r ∈ Algebra.adjoin K (F₀ : Set N), r ∈ Submodule.span K (F₀ : Set N) := by
      set M := Submodule.span K (F₀ : Set N)
      have hMM : ∀ a b, a ∈ M → b ∈ M → a * b ∈ M := by
        intro a b ha hb
        have := Submodule.mul_mem_mul ha hb
        rw [Submodule.span_mul_span] at this
        refine (Submodule.span_le.2 ?_) this
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact Submodule.subset_span (F₀.mul_mem hu hv)
      intro r hr
      have hle : Algebra.adjoin K (F₀ : Set N) ≤
          M.toSubalgebra (Submodule.subset_span F₀.one_mem) hMM :=
        Algebra.adjoin_le fun z hz => Submodule.subset_span hz
      exact hle hr
    -- `K[F₀]` is dense in `N` (Kuhlmann 2010, Lemma 4.9)
    set T' := (Algebra.adjoin K (F₀ : Set N)).toSubring with hT'
    have hF₀T : ∀ z ∈ F₀, z ∈ T' := fun z hz => Algebra.subset_adjoin hz
    have hKT : ∀ c : K, algebraMap K N c ∈ T' := fun c =>
      (Algebra.adjoin K (F₀ : Set N)).algebraMap_mem c
    have hval : ∀ r ∈ T', r ≠ 0 → ∃ c ∈ T', c ≠ 0 ∧ c⁻¹ ∈ T' ∧ O.valuation (r * c⁻¹) = 1 := by
      intro r _ hr0
      obtain ⟨c, hc0, h1, h2⟩ := hN.gauss.value_eq r hr0
      refine ⟨algebraMap K N c, hKT c, (_root_.map_ne_zero _).2 hc0,
        by rw [← map_inv₀]; exact hKT _, ?_⟩
      rw [← div_eq_mul_inv]
      refine le_antisymm ((O.valuation_le_one_iff _).2 h1) ?_
      have h2' := (O.valuation_le_one_iff _).2 h2
      have hne : O.valuation (r / algebraMap K N c) ≠ 0 :=
        (_root_.map_ne_zero _).2 (div_ne_zero hr0 ((_root_.map_ne_zero _).2 hc0))
      rw [← inv_div, map_inv₀] at h2'
      exact (inv_le_one₀ (pos_iff_ne_zero.2 hne)).1 h2'
    have hlift' : ∀ r ∈ T', O.valuation r = 1 → ∃ ℓ ∈ T', O.valuation (r * ℓ - 1) < 1 := by
      intro r _ hr1
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr1
      have hrinv : r⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hr1, inv_one]
      refine ⟨lift (resN O r⁻¹), hF₀T _ (hliftF₀ _), ?_⟩
      have hℓ : O.valuation (r⁻¹ - lift (resN O r⁻¹)) < 1 :=
        (resN_eq_resN_iff hrinv (hliftO _)).1 (hliftres _).symm
      have : r * lift (resN O r⁻¹) - 1 = r * -(r⁻¹ - lift (resN O r⁻¹)) := by
        field_simp; ring
      rw [this, map_mul, hr1, one_mul, Valuation.map_neg]
      exact hℓ
    have hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1 := ⟨ϖ, D.ne_zero, hϖv⟩
    set Fd := denseSubfield O T' hπ (isDenseIn_inv_of_residue D T' hval hlift') with hFd
    have hKx : ∀ w ∈ IntermediateField.adjoin K {x}, w ∈ Fd := by
      intro w hw
      have hle : IntermediateField.adjoin K {x} ≤ Fd.toIntermediateField (K := K)
          (fun c => isDenseIn_of_mem (hKT c)) := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact isDenseIn_of_mem (hF₀T x hxF₀)
      exact hle hw
    have hN₀ : ∀ z ∈ N₀, z ∈ Fd := fun z hz =>
      IsDenseIn.trans (T' := (IntermediateField.adjoin K {x} : Set N)) hKx (hdense' z hz)
    have hall : ∀ z : N, z ∈ Fd := by
      intro z
      by_cases hz0 : z = 0
      · rw [hz0]; exact Fd.zero_mem
      obtain ⟨c, hc0, h1, -⟩ := hN.gauss.value_eq z hz0
      obtain ⟨s, a, haN₀, hsum⟩ := hspan _ h1
      have hc : algebraMap K N c ≠ 0 := (_root_.map_ne_zero _).2 hc0
      have : z = algebraMap K N c * ∑ i ∈ s, a i * y ^ i := by
        rw [← hsum]; field_simp
      rw [this]
      refine Fd.mul_mem (isDenseIn_of_mem (hKT c)) (Fd.sum_mem fun i _ => ?_)
      exact Fd.mul_mem (hN₀ _ (haN₀ i)) (Fd.pow_mem (isDenseIn_of_mem (hF₀T y hyF₀)) i)
    intro z ε hε
    obtain ⟨r, hrT, hr⟩ := (IsDenseIn.trans (T := (T : Set N)) (T' := (T' : Set N))
      (fun w hw => hspanD w (hadj w hw)) (hall z)) ε hε
    obtain ⟨d, rfl⟩ := hrT
    exact ⟨d, hr⟩
  · -- the height
    refine ⟨fun z => sInf {n | ∃ c ∈ Bb₀, resN O z = c ^ p ^ n}, ?_⟩
    have hsInf : ∀ c ∈ Bb₀, ∀ n : ℕ,
        sInf {n' | ∃ c' ∈ Bb₀, resN O (lift c ^ p ^ n) = c' ^ p ^ n'} = n := by
      intro c hc n
      have hmem : n ∈ {n' | ∃ c' ∈ Bb₀, resN O (lift c ^ p ^ n) = c' ^ p ^ n'} :=
        ⟨c, hc, hresl c n⟩
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n, hmem⟩ fun n' ⟨c', hc', h⟩ => ?_)
      rw [hresl] at h
      exact (eq_and_eq_of_pow_pow_eq p hc.2 hc'.2 h).2.le
    rintro w (rfl | ⟨c, hc, n, rfl⟩) hw1
    · exact absurd rfl hw1
    · simp only
      rw [← pow_mul, ← pow_succ, hsInf c hc n, hsInf c hc (n + 1)]
      omega

end Construction

end DartLean
