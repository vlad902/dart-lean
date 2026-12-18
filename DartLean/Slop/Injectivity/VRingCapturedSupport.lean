module

public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.Injectivity.VRingSummation

@[expose] public section

/-! # Abelian idempotents in regular self-injective rings

Finite common right fixed vectors yield a simple left module fixed by a whole family. This
constructs simple modules from iterated halvings and from finite dual families of unbounded
length in central factors. If the simples hit by an idempotent are injective, the summation
obstruction bounds the local copy counts, so the local abelian idempotents give a full abelian
idempotent on its central support.
-/

namespace DartLean.VRingCapturedSupport

universe u

variable {Q : Type u} [Ring Q]

/-- If every finite initial segment of the family and (e) have a common nonzero right fixed
vector, there is a simple left module with a nonzero vector fixed by the entire family and
by (e). -/
theorem exists_simple_fixed (e : Q) (g : ℕ → Q)
    (hfinite : ∀ n : ℕ, ∃ r : Q, r ≠ 0 ∧ e * r = r ∧ ∀ i ≤ n, g i * r = r) :
    ∃ L : Ideal Q, ∃ _ : L.IsMaximal,
      ∃ t : Q ⧸ (L : Submodule Q Q), t ≠ 0 ∧ e • t = t ∧ ∀ i, g i • t = t := by
  let S : Set Q := insert (1 - e) (Set.range fun i => 1 - g i)
  let N : Ideal Q := Ideal.span S
  have hbounded {a : Q} (ha : a ∈ N) :
      ∃ n : ℕ, ∀ r : Q, e * r = r → (∀ i ≤ n, g i * r = r) → a * r = 0 := by
    refine Submodule.span_induction (p := fun a _ => ∃ n : ℕ, ∀ r : Q, e * r = r →
      (∀ i ≤ n, g i * r = r) → a * r = 0) ?_ ?_ ?_ ?_ ha
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
      · exact ⟨0, fun r he _ => by rw [sub_mul, one_mul, he, sub_self]⟩
      · exact ⟨i, fun r _ hg => by rw [sub_mul, one_mul, hg i le_rfl, sub_self]⟩
    · exact ⟨0, fun r _ _ => zero_mul r⟩
    · rintro a b _ _ ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨max n m, fun r he hg => by
        rw [add_mul, hn r he (fun i hi => hg i (hi.trans (le_max_left _ _))),
          hm r he (fun i hi => hg i (hi.trans (le_max_right _ _))), zero_add]⟩
    · rintro c a _ ⟨n, hn⟩
      exact ⟨n, fun r he hg => by rw [smul_eq_mul, mul_assoc, hn r he hg, mul_zero]⟩
  have hproper : N ≠ ⊤ := by
    intro ht
    obtain ⟨n, hn⟩ := hbounded (show (1 : Q) ∈ N from ht ▸ Submodule.mem_top)
    obtain ⟨r, hr, he, hg⟩ := hfinite n
    exact hr (by simpa using hn r he hg)
  obtain ⟨L, hL, hNL⟩ := Ideal.exists_le_maximal N hproper
  let q : Q →ₗ[Q] Q ⧸ (L : Submodule Q Q) := Submodule.mkQ L
  have hfix (a : Q) (ha : 1 - a ∈ S) : a • q 1 = q 1 := by
    have hz : q (1 - a) = 0 := by
      change Submodule.Quotient.mk (p := (L : Submodule Q Q)) (1 - a) = 0
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr (hNL (Ideal.subset_span ha))
    have hqa : q a = q 1 := by
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
    rw [← map_smul, smul_eq_mul, mul_one, hqa]
  refine ⟨L, hL, q 1, ?_, hfix e (Set.mem_insert _ _), fun i => ?_⟩
  · intro hz
    exact hL.ne_top (Ideal.eq_top_of_isUnit_mem _ ((Submodule.Quotient.mk_eq_zero _).mp hz) isUnit_one)
  · exact hfix (g i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)


section CentralFactors

variable {ι : Type*} {c : ι → Q}
variable (hc : ∀ i, IsIdempotentElem (c i)) (hcen : ∀ i, c i ∈ Set.center Q)

/-- Projection onto a product of central factors. -/
def factorMap : Q →+* (∀ i, (hc i).Corner) where
  toFun x i := PIRegularSI.cproj (hc i) (hcen i) x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' x y := funext fun _ => map_add _ x y
  map_mul' x y := funext fun _ => map_mul _ x y

theorem factorMap_surjective_of_baer_op (hbaer : Module.Baer Qᵐᵒᵖ Qᵐᵒᵖ)
    (horth : ∀ i j, i ≠ j → c i * c j = 0) :
    Function.Surjective (factorMap hc hcen) := by
  intro a
  obtain ⟨x, hx⟩ := exists_mul_eq_of_orthogonal' hbaer
    (h := fun i => MulOpposite.op (c i)) (c := fun i => MulOpposite.op (a i).val)
    (fun i j h => by rw [← MulOpposite.op_mul, horth j i h.symm]; rfl)
    (fun i => by rw [← MulOpposite.op_mul, Corner.val_mul (hc i) (a i)])
  refine ⟨x.unop, funext fun i => Subtype.ext ?_⟩
  have hh : x.unop * c i = (a i).val := congrArg MulOpposite.unop (hx i)
  rwa [Semigroup.mem_center_iff.mp (hcen i)] at hh

theorem factorMap_injective (hfaith : ∀ x : Q, (∀ i, c i * x = 0) → x = 0) :
    Function.Injective (factorMap hc hcen) := by
  intro x y heq
  apply sub_eq_zero.mp
  apply hfaith
  intro i
  have hi := congrArg (fun f : ∀ i, (hc i).Corner => (f i).val) heq
  exact mul_sub (c i) x y |>.trans (sub_eq_zero.mpr hi)


/-- Dual sequences in central factors glue to dual sequences over the ring. If arbitrarily
long initial segments have a nonzero common fixed vector supported on a single factor, the
glued sequence has a common fixed vector in a simple module. -/
theorem exists_simple_fixed_of_factors
    (hs : Function.Surjective (factorMap hc hcen))
    (hfaith : ∀ x : Q, (∀ i, c i * x = 0) → x = 0)
    (e : Q) (g x y : ℕ → ∀ i, (hc i).Corner)
    (hid : ∀ n i, IsIdempotentElem (g n i))
    (hstep : ∀ n i, g n i * g (n + 1) i = g (n + 1) i)
    (hdual : ∀ n m i, y n i * x m i = if n = m then g n i else 0)
    (hleft : ∀ n i, g n i * y n i = y n i)
    (hright : ∀ n i, x n i * g n i = x n i)
    (hfinite : ∀ n : ℕ, ∃ i, ∃ r : (hc i).Corner, r ≠ 0 ∧
      factorMap hc hcen e i * r = r ∧ ∀ j ≤ n, g j i * r = r) :
    ∃ G X Y : ℕ → Q,
      (∀ n, IsIdempotentElem (G n)) ∧ (∀ n, G n * G (n + 1) = G (n + 1)) ∧
      (∀ n m, Y n * X m = if n = m then G n else 0) ∧
      (∀ n, G n * Y n = Y n) ∧ (∀ n, X n * G n = X n) ∧
      ∃ L : Ideal Q, ∃ _ : L.IsMaximal,
        ∃ t : Q ⧸ (L : Submodule Q Q), t ≠ 0 ∧ e • t = t ∧ ∀ i, G i • t = t := by
  classical
  let f := factorMap hc hcen
  have hf : Function.Injective f := factorMap_injective hc hcen hfaith
  choose G hG using fun n => hs (g n)
  choose X hX using fun n => hs (x n)
  choose Y hY using fun n => hs (y n)
  refine ⟨G, X, Y, fun n => hf ?_, fun n => hf ?_, fun n m => hf ?_,
    fun n => hf ?_, fun n => hf ?_, exists_simple_fixed e G ?_⟩
  · rw [map_mul, hG]
    exact funext fun i => (hid n i).eq
  · rw [map_mul, hG, hG]
    exact funext fun i => hstep n i
  · rw [map_mul, hY, hX]
    split_ifs with h
    · rw [hG]
      exact funext fun i => (hdual n m i).trans (ite_eq_left h)
    · rw [map_zero]
      exact funext fun i => (hdual n m i).trans (ite_eq_right h)
  · rw [map_mul, hG, hY]
    exact funext fun i => hleft n i
  · rw [map_mul, hG, hX]
    exact funext fun i => hright n i
  · intro n
    obtain ⟨i, r, hr, he, hg⟩ := hfinite n
    let a : ∀ j, (hc j).Corner := Function.update 0 i r
    obtain ⟨s, hs⟩ := hs a
    have ha : a i = r := by simp [a]
    refine ⟨s, ?_, ?_, fun j hj => ?_⟩
    · intro hz
      have hh := congrFun hs i
      rw [hz, map_zero, ha] at hh
      exact hr hh.symm
    · apply hf
      rw [map_mul, hs]
      funext k
      by_cases hk : k = i
      · subst k
        change f e i * a i = a i
        rw [ha]
        exact he
      · have hk' : a k = 0 := by simp [a, hk]
        change f e k * a k = a k
        rw [hk', mul_zero]
    · apply hf
      rw [map_mul, hG, hs]
      funext k
      by_cases hk : k = i
      · subst k
        change g j i * a i = a i
        rw [ha]
        exact hg j hj
      · have hk' : a k = 0 := by simp [a, hk]
        change g j k * a k = a k
        rw [hk', mul_zero]

/-- Finite dual families of unbounded length on central factors give a simple module carrying
an infinite dual family. The resulting simple is hit by (p) if each local base idempotent
factors through the corresponding image of (p). -/
theorem exists_simple_hit_of_unbounded_copies
    (hs : Function.Surjective (factorMap hc hcen))
    (hfaith : ∀ x : Q, (∀ i, c i * x = 0) → x = 0)
    (p : Q) (f : ∀ i, (hc i).Corner) (length : ι → ℕ)
    (x y : ℕ → ∀ i, (hc i).Corner)
    (hid : ∀ i, IsIdempotentElem (f i))
    (hdual : ∀ i n m, n < length i → m < length i →
      y n i * x m i = if n = m then f i else 0)
    (hfactor : ∀ i, ∃ a b : (hc i).Corner, a * factorMap hc hcen p i * b = f i)
    (hunbounded : ∀ n : ℕ, ∃ i, n < length i ∧ f i ≠ 0) :
    ∃ G X Y : ℕ → Q,
      (∀ n, IsIdempotentElem (G n)) ∧ (∀ n, G n * G (n + 1) = G (n + 1)) ∧
      (∀ n m, Y n * X m = if n = m then G n else 0) ∧
      (∀ n, G n * Y n = Y n) ∧ (∀ n, X n * G n = X n) ∧
      ∃ L : Ideal Q, ∃ _ : L.IsMaximal,
        ∃ t : Q ⧸ (L : Submodule Q Q), t ≠ 0 ∧ (∀ i, G i • t = t) ∧
          ∃ s : Q ⧸ (L : Submodule Q Q), p • s ≠ 0 := by
  classical
  have hf := factorMap_injective hc hcen hfaith
  obtain ⟨e, he⟩ := hs f
  choose a b hab using hfactor
  obtain ⟨A, hA⟩ := hs a
  obtain ⟨B, hB⟩ := hs b
  have heq : A * p * B = e := by
    apply hf
    rw [map_mul, map_mul, hA, hB, he]
    exact funext hab
  let G n i := if n < length i then f i else 0
  let X n i := if n < length i then x n i * f i else 0
  let Y n i := if n < length i then f i * y n i else 0
  have hGid (n i) : IsIdempotentElem (G n i) := by
    by_cases h : n < length i <;> simp [G, h, (hid i).eq, IsIdempotentElem]
  have hGstep (n i) : G n i * G (n + 1) i = G (n + 1) i := by
    by_cases h : n + 1 < length i
    · simp [G, h, show n < length i by omega, (hid i).eq]
    · simp [G, h]
  have hd (n m i) : Y n i * X m i = if n = m then G n i else 0 := by
    by_cases hn : n < length i
    · by_cases hm : m < length i
      · simp only [X, Y, G, hn, hm, ite_true]
        rw [mul_assoc, ← mul_assoc (y n i), hdual i n m hn hm]
        by_cases h : n = m <;> simp [h, (hid i).eq]
      · simp [X, Y, G, hn, hm, show n ≠ m by omega]
    · simp [X, Y, G, hn]
  have hl (n i) : G n i * Y n i = Y n i := by
    by_cases h : n < length i <;> simp [G, Y, h, ← mul_assoc, (hid i).eq]
  have hr (n i) : X n i * G n i = X n i := by
    by_cases h : n < length i <;> simp [G, X, h, mul_assoc, (hid i).eq]
  have hfin (n : ℕ) : ∃ i, ∃ r : (hc i).Corner, r ≠ 0 ∧
      factorMap hc hcen e i * r = r ∧ ∀ j ≤ n, G j i * r = r := by
    obtain ⟨i, hi, hne⟩ := hunbounded n
    refine ⟨i, f i, hne, ?_, fun j hj => ?_⟩
    · rw [he, (hid i).eq]
    · simp [G, hj.trans_lt hi, (hid i).eq]
  obtain ⟨g, x', y', hgid, hgstep, hdual', hleft, hright, L, hL, t, ht, het, hgt⟩ :=
    exists_simple_fixed_of_factors hc hcen hs hfaith e G X Y hGid hGstep hd hl hr hfin
  refine ⟨g, x', y', hgid, hgstep, hdual', hleft, hright, L, hL, t, ht, hgt, B • t, ?_⟩
  intro hz
  have hzero : (A * p * B) • t = 0 := by rw [mul_smul, mul_smul, hz, smul_zero]
  rw [heq, het] at hzero
  exact ht hzero

/-- If all simple modules hit by (p) are injective, the local finite copy counts are bounded.
Local full abelian idempotents that factor through (p) then give a full abelian idempotent
that factors through (p). -/
theorem exists_full_abelian_of_local_counts
    (hs : Function.Surjective (factorMap hc hcen))
    (hfaith : ∀ x : Q, (∀ i, c i * x = 0) → x = 0)
    (hreg : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    (p : Q) (f : ∀ i, (hc i).Corner) (length : ι → ℕ)
    (x y : ℕ → ∀ i, (hc i).Corner)
    (hid : ∀ i, IsIdempotentElem (f i)) (hab : ∀ i, IsAbelianIdem (f i))
    (hne : ∀ i, f i ≠ 0)
    (hdual : ∀ i n m, n < length i → m < length i →
      y n i * x m i = if n = m then f i else 0)
    (hfactor : ∀ i, ∃ a b : (hc i).Corner, a * factorMap hc hcen p i * b = f i)
    (hgen : ∀ i K, length i ≤ K → ∃ a b : Fin (K + 2) → (hc i).Corner,
      ∑ j, a j * f i * b j = 1)
    (hV : ∀ (L : Ideal Q), L.IsMaximal → (∃ s : Q ⧸ (L : Submodule Q Q), p • s ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q))) :
    ∃ e : Q, IsIdempotentElem e ∧ IsAbelianIdem e ∧ (∃ a b : Q, a * p * b = e) ∧
      ∃ K : ℕ, ∃ α β : Fin (K + 2) → Q, ∑ j, α j * e * β j = 1 := by
  classical
  have hf := factorMap_injective hc hcen hfaith
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, length i ≤ K := by
    by_contra! h
    obtain ⟨G, X, Y, _, hstep, hY, hGY, hXG, L, hL, t, ht, hGt, hhit⟩ :=
      exists_simple_hit_of_unbounded_copies hc hcen hs hfaith p f length x y hid hdual hfactor
        (fun n => by obtain ⟨i, hi⟩ := h n; exact ⟨i, hi, hne i⟩)
    let _ : IsSimpleModule Q (Q ⧸ (L : Submodule Q Q)) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
    have hXY (i : ℕ) : Y i * X i = G i := by simp [hY]
    exact VRingSummation.not_injective_of_orthogonal_copies hreg hI
      (p := fun i => X i * Y i) ht hGt hstep
      (fun i j hij => by
        rw [mul_assoc, ← mul_assoc (Y i), hY i j, ite_eq_right hij, zero_mul, mul_zero])
      (fun i => by rw [mul_assoc, hXY, hXG])
      hGY
      (fun i => by rw [← mul_assoc, hXY, hGY])
      hXY (hV L hL hhit)
  obtain ⟨e, he⟩ := hs f
  choose a b hab' using hfactor
  obtain ⟨A, hA⟩ := hs a
  obtain ⟨B, hB⟩ := hs b
  choose α β hαβ using fun i => hgen i K (hK i)
  choose C hC using fun j => hs (fun i => α i j)
  choose D hD using fun j => hs (fun i => β i j)
  refine ⟨e, hf ?_, ?_, ⟨A, B, ?_⟩, K, C, D, ?_⟩
  · rw [map_mul, he]
    exact funext fun i => (hid i).eq
  · intro q hq heq hqe s
    apply hf
    let π := factorMap hc hcen
    change π e = f at he
    change π (q * (e * s * e)) = π (e * s * e * q)
    simp only [map_mul, he]
    funext i
    exact hab i (π q i) ((hq.map π).map (Pi.evalRingHom _ i))
      (congrFun (show f * π q = π q by rw [← he, ← map_mul, heq]) i)
      (congrFun (show π q * f = π q by rw [← he, ← map_mul, hqe]) i) (π s i)
  · apply hf
    rw [map_mul, map_mul, hA, hB, he]
    exact funext hab'
  · apply hf
    rw [map_sum, map_one]
    funext i
    rw [Finset.sum_apply]
    simpa only [map_mul, hC, hD, he, Pi.mul_apply, Pi.one_apply] using hαβ i

end CentralFactors

/-- Iterated halving below an idempotent with no abelian subidempotent. The last decreasing
idempotent gives a common nonzero right fixed vector for each finite prefix. -/
theorem exists_nested_copies (hreg : IsVonNeumannRegular Q) (hcs : IsCSRing Q)
    {d : Q} (hd : IsIdempotentElem d) (hd0 : d ≠ 0)
    (hno : ∀ f : Q, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0) :
    ∃ G P X Y : ℕ → Q,
      (∀ i, G i * G (i + 1) = G (i + 1) ∧ G (i + 1) * G i = G (i + 1)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∀ i, P i * X i = X i) ∧ (∀ i, G i * Y i = Y i) ∧ (∀ i, Y i * P i = Y i) ∧
      (∀ i, X i * G i = X i) ∧ (∀ i, Y i * X i = G i) ∧
      ∀ n : ℕ, ∃ r : Q, r ≠ 0 ∧ d * r = r ∧ r * d = r ∧
        ∀ i ≤ n, G i * r = r ∧ r * G i = r := by
  classical
  let Sub := {q : Q // IsIdempotentElem q ∧ q ≠ 0 ∧ q * d = q ∧ d * q = q}
  have next (q : Sub) : ∃ g : Sub, ∃ p x y : Q,
      q.val * g.val = g.val ∧ g.val * q.val = g.val ∧ q.val * p = p ∧ p * q.val = p ∧
      p * g.val = 0 ∧ g.val * p = 0 ∧ p * x = x ∧ g.val * y = y ∧
      y * p = y ∧ x * g.val = x ∧ y * x = g.val := by
    obtain ⟨g, p, y, x, hgi, _, hgp, hpg, hqg, hgq, hqp, hpq, hgy, hyp, hpx, hxg, hyx, _, hann⟩ :=
      exists_halving hreg hcs
        (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
        hno q.property.1 q.property.2.2.1
    have hg0 : g ≠ 0 := by
      intro h
      exact q.property.2.1 (by simpa using hann 1 (by simp [h]))
    refine ⟨⟨g, hgi, hg0, ?_, ?_⟩, p, x, y, hqg, hgq, hqp, hpq, hpg, hgp,
      hpx, hgy, hyp, hxg, hyx⟩
    · rw [← hgq, mul_assoc, q.property.2.2.1, hgq]
    · rw [← hqg, ← mul_assoc, q.property.2.2.2, hqg]
  choose nextG nextP nextX nextY hspec using next
  let D : ℕ → Sub := fun n => Nat.rec ⟨d, hd, hd0, hd.eq, hd.eq⟩ (fun _ q => nextG q) n
  let G n := (D (n + 1)).val
  let P n := nextP (D n)
  let X n := nextX (D n)
  let Y n := nextY (D n)
  have step (n : ℕ) : (D n).val * (D (n + 1)).val = (D (n + 1)).val ∧
      (D (n + 1)).val * (D n).val = (D (n + 1)).val :=
    ⟨(hspec (D n)).1, (hspec (D n)).2.1⟩
  have absorption {i j : ℕ} (h : i ≤ j) :
      (D i).val * (D j).val = (D j).val ∧ (D j).val * (D i).val = (D j).val := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨(D i).property.1.eq, (D i).property.1.eq⟩
    | succ j _ ih =>
      have ⟨h₁, h₂⟩ := step j
      exact ⟨by rw [← h₁, ← mul_assoc, ih.1], by rw [← h₂, mul_assoc, ih.2]⟩
  have orth (i j : ℕ) (hij : i < j) : P i * P j = 0 ∧ P j * P i = 0 := by
    have ⟨_, _, hqp, hpq, _, _, _⟩ := hspec (D j)
    have ⟨_, _, _, _, hpg, hgp, _⟩ := hspec (D i)
    have ⟨hle, hge⟩ := absorption hij
    change (D (i + 1)).val * (D j).val = (D j).val at hle
    change (D j).val * (D (i + 1)).val = (D j).val at hge
    have hl : (D (i + 1)).val * P j = P j := by
      change (D (i + 1)).val * nextP (D j) = nextP (D j)
      rw [← hqp, ← mul_assoc, hle]
    have hr : P j * (D (i + 1)).val = P j := by
      change nextP (D j) * (D (i + 1)).val = nextP (D j)
      rw [← hpq, mul_assoc, hge]
    constructor
    · calc
        P i * P j = P i * ((D (i + 1)).val * P j) := by rw [hl]
        _ = 0 := by rw [← mul_assoc, show P i * (D (i + 1)).val = 0 from hpg, zero_mul]
    · calc
        P j * P i = (P j * (D (i + 1)).val) * P i := by rw [hr]
        _ = 0 := by rw [mul_assoc, show (D (i + 1)).val * P i = 0 from hgp, mul_zero]
  refine ⟨G, P, X, Y, fun i => step (i + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    obtain h | h := lt_or_gt_of_ne hne
    · exact (orth i j h).1
    · exact (orth j i h).2
  · intro i
    obtain ⟨_, _, _, _, _, _, hpx, _⟩ := hspec (D i)
    exact hpx
  · intro i
    obtain ⟨_, _, _, _, _, _, _, hgy, _⟩ := hspec (D i)
    exact hgy
  · intro i
    obtain ⟨_, _, _, _, _, _, _, _, hyp, _⟩ := hspec (D i)
    exact hyp
  · intro i
    obtain ⟨_, _, _, _, _, _, _, _, _, hxg, _⟩ := hspec (D i)
    exact hxg
  · intro i
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hyx⟩ := hspec (D i)
    exact hyx
  · exact fun n => ⟨(D (n + 1)).val, (D (n + 1)).property.2.1, (D (n + 1)).property.2.2.2,
      (D (n + 1)).property.2.2.1, fun i hi => absorption (Nat.succ_le_succ hi)⟩

open MulOpposite in
/-- Central fragments with abelian subidempotents of `p` yield a full abelian idempotent
factoring through `p`, provided the simple modules hit by `p` are injective. -/
theorem exists_full_abelian_of_dense_subidempotents
    (hreg : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    [IsDedekindFiniteMonoid Qᵐᵒᵖ] (p : Q)
    (hdense : ∀ w : Qᵐᵒᵖ, IsIdempotentElem w → w ∈ Set.center Qᵐᵒᵖ → w ≠ 0 →
      ∃ d : Q, IsIdempotentElem d ∧ IsAbelianIdem d ∧ d ≠ 0 ∧ d * p = d ∧
        p * d = d ∧ op d * w = op d)
    (hV : ∀ (L : Ideal Q), L.IsMaximal → (∃ s : Q ⧸ (L : Submodule Q Q), p • s ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q))) :
    ∃ e : Q, IsIdempotentElem e ∧ IsAbelianIdem e ∧ (∃ a b : Q, a * p * b = e) ∧
      ∃ K : ℕ, ∃ α β : Fin (K + 2) → Q, ∑ j, α j * e * β j = 1 := by
  classical
  have hrego : IsVonNeumannRegular Qᵐᵒᵖ := by
    intro x
    obtain ⟨y, hy⟩ := hreg x.unop
    exact ⟨op y, unop_injective (by simpa [mul_assoc] using hy)⟩
  let good (v : Qᵐᵒᵖ) := ∃ d : Q, IsIdempotentElem d ∧ IsAbelianIdem d ∧
    d * p = d ∧ p * d = d ∧ ∃ L, SPRRegularSI.CountData (op d) v L
  have hd (w : Qᵐᵒᵖ) (hw : IsIdempotentElem w) (hwc : w ∈ Set.center Qᵐᵒᵖ) (hw0 : w ≠ 0) : ∃ v : Qᵐᵒᵖ, IsIdempotentElem v ∧ v ∈ Set.center Qᵐᵒᵖ ∧
      good v ∧ v ≠ 0 ∧ v * w = v := by
    obtain ⟨d, hdi, hda, hd0, hdp, hpd, hdw⟩ := hdense w hw hwc hw0
    have hdi' : IsIdempotentElem (op d) := congrArg op hdi.eq
    obtain ⟨v, hvi, hvc, hv0, hvw, L, hL⟩ := SPRRegularSI.exists_countData
      hrego hI hdi' hw hwc (by rw [hdw]; exact fun h => hd0 (op_injective h))
    exact ⟨v, hvi, hvc, ⟨d, hdi, hda, hdp, hpd, L, hL⟩, hv0, hvw⟩
  obtain ⟨F, hF, horth, hfaith⟩ := exists_orthogonal_central_family
    (isSemiprime_of_isVonNeumannRegular hrego)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hrego) (isCSRing_of_injective hI)
    (Q := fun v => IsIdempotentElem v ∧ v ∈ Set.center Qᵐᵒᵖ ∧ good v ∧ v ≠ 0)
    (fun _ hv => ⟨hv.2.1, hv.2.2.2⟩) (by
      intro w hw hwc hw₀
      obtain ⟨v, hvi, hvc, hg, hv₀, hvw⟩ := hd w hw hwc hw₀
      exact ⟨v, ⟨hvi, hvc, hg, hv₀⟩, hvw⟩)
  let c (i : F) : Q := i.val.unop
  have hc (i : F) : IsIdempotentElem (c i) := congrArg unop (hF i i.property).1.eq
  have hcen (i : F) : c i ∈ Set.center Q := by
    rw [Semigroup.mem_center_iff]
    intro x
    exact congrArg unop (Semigroup.mem_center_iff.mp (hF i i.property).2.1 (op x)).symm
  let π := factorMap hc hcen
  choose d hdi hda hdp hpd L hL using fun i : F => (hF i i.property).2.2.1
  choose α β hαβ using fun i => (hL i).1
  choose x y hxy _ _ _ using fun i => (hL i).2
  let f i := π (d i) i
  have hcv (i : F) : π (c i) i = 1 := Subtype.ext (hc i).eq
  have hsum (i : F) : ∑ j ∈ Finset.range (L i + 2),
      π (β i j).unop i * f i * π (α i j).unop i = 1 := by
    let ψ := PIRegularSI.cproj (hc i) (hcen i)
    have h := congrArg (fun z : Qᵐᵒᵖ => ψ z.unop) (hαβ i)
    change ψ (unop (∑ j ∈ Finset.range (L i + 2), α i j * op (d i) * β i j)) =
      ψ (c i) at h
    rw [Finset.unop_sum, map_sum] at h
    change (∑ j ∈ Finset.range (L i + 2), ψ (β i j).unop * ψ (d i) * ψ (α i j).unop) = 1
    simpa only [unop_mul, unop_op, map_mul, ← mul_assoc, show ψ (c i) = 1 from hcv i] using h
  have hne (i : F) : f i ≠ 0 := by
    intro hz
    have hh := hsum i
    simp [hz] at hh
    exact (hF i i.property).2.2.2 (unop_injective (congrArg Subtype.val hh.symm))
  refine exists_full_abelian_of_local_counts hc hcen
    (factorMap_surjective_of_baer_op hc hcen (Module.Baer.of_injective hI)
      (fun i j h => congrArg unop
        (horth j j.property i i.property (fun e => h (Subtype.ext e.symm)))))
    (fun z hz => op_injective (hfaith (op z) fun v hv =>
      unop_injective (by
        change v.unop * z = 0
        exact hz ⟨v, hv⟩)))
    hreg hI p f (fun i => L i + 1) (fun n i => π (y i n).unop i) (fun n i => π (x i n).unop i)
    (fun i => (hdi i).map (PIRegularSI.cproj (hc i) (hcen i)))
    (fun i => PIRegularSI.isAbelianIdem_cproj (hc i) (hcen i) (hdi i) (hda i))
    hne ?_ ?_ ?_ hV
  · intro i n m hn hm
    let ψ := PIRegularSI.cproj (hc i) (hcen i)
    change ψ (x i n).unop * ψ (y i m).unop = if n = m then ψ (d i) else 0
    rw [← map_mul, ← unop_mul, hxy i m n (by omega) (by omega)]
    by_cases h : n = m
    · simp [h, show ψ i.val.unop = 1 from hcv i]
    · simp [h, Ne.symm h]
  · intro i
    let ψ := PIRegularSI.cproj (hc i) (hcen i)
    refine ⟨ψ (d i), 1, ?_⟩
    change ψ (d i) * ψ p * 1 = ψ (d i)
    rw [mul_one, ← map_mul, hdp i]
  · intro i K hK
    refine ⟨fun j => if j.val < L i + 2 then π (β i j).unop i else 0,
      fun j => π (α i j).unop i, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (if j < L i + 2 then π (β i j).unop i else 0) * f i * π (α i j).unop i),
      ← Finset.sum_range_add_sum_Ico _ (show L i + 2 ≤ K + 2 by omega)]
    have hfirst : ∑ j ∈ Finset.range (L i + 2),
        (if j < L i + 2 then π (β i j).unop i else 0) * f i * π (α i j).unop i =
        ∑ j ∈ Finset.range (L i + 2), π (β i j).unop i * f i * π (α i j).unop i :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
    have hlast : ∑ j ∈ Finset.Ico (L i + 2) (K + 2),
        (if j < L i + 2 then π (β i j).unop i else 0) * f i * π (α i j).unop i = 0 := by
      exact Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1), zero_mul, zero_mul]
    rw [hfirst, hlast, add_zero, hsum]

end DartLean.VRingCapturedSupport
