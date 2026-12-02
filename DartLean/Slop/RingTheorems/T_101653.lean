module

public import DartLean.Slop.PI.PIMatrixRegev
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingTheorems.T_124

@[expose] public section

/-! # Strong π-regularity of co-Hopfian Rickart PI rings

Let `e i` generate the left annihilator of `a ^ i`. Right multiplication by
`B i = (1 - e (i + 1)) * a` lowers the filtration by left annihilators of powers of `a`.
It vanishes on the `(i + 1)`-st filtration term. Evaluating a multilinear identity at these
elements retains just the ordered product on the appropriate filtration term. This proves
that the power annihilators stabilize. At a stationary index `0 < n`, co-Hopfianity makes
`a ^ n + e n` a unit, giving strong π-regularity.

The converse follows from strong π-regularity implying co-Hopfianity. A literature
search found no published source for this equivalence.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem fixed_of_mem_span {x e : R} (he : IsIdempotentElem e)
    (hx : x ∈ Ideal.span ({e} : Set R)) : x * e = x := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mul_assoc, he.eq]

private theorem powerKernel_step (hPI : P_51 R) (hRickart : P_72.left R) (a : R) :
    ∃ n : ℕ, ∀ x : R, x * a ^ (n + 1) = 0 → x * a ^ n = 0 := by
  classical
  obtain ⟨n, c, hc, hid⟩ := P51.Regev.exists_perm_identity (P_51.symmetric hPI)
  choose e he hspan using fun i : ℕ => P_72_left_iff_exists_isIdempotentElem.mp hRickart (a ^ i)
  have hekill (i : ℕ) : e i * a ^ i = 0 :=
    mem_leftAnnihilator_singleton.mp (hspan i ▸ Ideal.mem_span_singleton_self (e i))
  have liftZero {x : R} {i j : ℕ} (hij : i ≤ j) (hx : x * a ^ i = 0) :
      x * a ^ j = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, ← mul_assoc, hx, zero_mul]
  let B (i : ℕ) : R := (1 - e (i + 1)) * a
  have Bkill {x : R} {i j : ℕ} (hji : j ≤ i + 1) (hx : x * a ^ j = 0) : x * B i = 0 := by
    have hmem := mem_leftAnnihilator_singleton.mpr (liftZero hji hx)
    rw [hspan] at hmem
    simp [B, ← mul_assoc, mul_sub, fixed_of_mem_span (he _) hmem]
  have Bstep {x : R} {i j : ℕ} (hx : x * a ^ (j + 1) = 0) :
      x * B i * a ^ j = 0 := by
    by_cases h : j ≤ i
    · rw [Bkill (by omega : j + 1 ≤ i + 1) hx, zero_mul]
    · have hkill : e (i + 1) * a ^ (j + 1) = 0 :=
        liftZero (by omega) (hekill (i + 1))
      simp only [B, mul_assoc, ← pow_succ', mul_sub, one_mul, sub_mul, hx, hkill, mul_zero,
        sub_zero]
  have Btop (x : R) (i : ℕ) : x * B i * a ^ i = x * a ^ (i + 1) := by
    simp only [B, mul_assoc, ← pow_succ', sub_mul, one_mul, hekill, sub_zero]
  let prod (l : List ℕ) : R := (l.map B).reverse.prod
  have snoc (l : List ℕ) (i : ℕ) : prod (l ++ [i]) = B i * prod l := by simp [prod]
  have kill {k : ℕ} {l : List ℕ} {x : R} (hx : x * a ^ (k + 1) = 0)
      (hbig : ∃ i ∈ l, k ≤ i) : x * prod l = 0 := by
    induction l using List.reverseRecOn generalizing x with
    | nil => simp at hbig
    | append_singleton l i ih =>
      rw [snoc, ← mul_assoc]
      by_cases hi : k ≤ i
      · rw [Bkill (by omega : k + 1 ≤ i + 1) hx, zero_mul]
      · apply ih
        · exact liftZero (Nat.le_succ k) (Bstep hx)
        · obtain ⟨j, hj, hjk⟩ := hbig
          rcases List.mem_append.mp hj with hj | hj
          · exact ⟨j, hj, hjk⟩
          · obtain rfl := List.mem_singleton.mp hj
            exact (hi hjk).elim
  have evaluate (k : ℕ) (l : List ℕ) (hlen : l.length = k) (hnd : l.Nodup)
      (hidx : ∀ i ∈ l, i < k) (x : R) (hx : x * a ^ (k + 1) = 0) :
      x * prod l = if l = List.range k then x * a ^ k else 0 := by
    induction k generalizing l x with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp hlen
      subst l
      simp [prod]
    | succ k ih =>
      rcases l.eq_nil_or_concat' with rfl | ⟨l, i, rfl⟩
      · simp at hlen
      have hlen' : l.length = k := by simpa using hlen
      obtain ⟨hnd', -, hdisj⟩ := List.nodup_append'.mp hnd
      have hi : i < k + 1 := hidx _ (by simp)
      rw [snoc, ← mul_assoc]
      by_cases hik : i = k
      · subst i
        rw [ih l hlen' hnd' (fun j hj => by
          have hlt := hidx j (by simp [hj])
          have hne : j ≠ k := fun heq => hdisj hj (by simp [heq])
          omega) _ (Bstep hx), Btop, List.range_succ]
        simp only [List.append_cancel_right_eq]
      · have hk : k ∈ l := by
          by_contra hk
          have hlt : ∀ j ∈ l ++ [i], j < k := by
            intro j hj
            have := hidx j hj
            have hne : j ≠ k := by
              rcases List.mem_append.mp hj with hj | hj
              · exact fun h => hk (h ▸ hj)
              · simpa only [List.mem_singleton.mp hj] using hik
            omega
          have hsub : (l ++ [i]).toFinset ⊆ Finset.range k := by
            simpa only [Finset.subset_iff, List.mem_toFinset, Finset.mem_range] using hlt
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range] at hcard
          omega
        have hne : l ++ [i] ≠ List.range (k + 1) := by
          intro h
          rw [List.range_succ] at h
          exact hik (by simpa using congrArg List.getLast? h)
        rw [ite_eq_right (fun h => (hne h).elim)]
        exact kill (Bstep hx) ⟨k, hk, le_rfl⟩
  refine ⟨n, fun x hx => ?_⟩
  have heval (σ : Equiv.Perm (Fin n)) :
      x * unop ((List.ofFn fun i => op (B (σ i).val)).prod) =
        if σ = 1 then x * a ^ n else 0 := by
    let l := List.ofFn fun i => (σ i).val
    have hl : l = List.range n ↔ σ = 1 := by
      have hrange : List.ofFn (fun i : Fin n => i.val) = List.range n := by
        apply List.ext_getElem (by simp)
        intro j hj hj'
        simp
      rw [← hrange, List.ofFn_inj]
      constructor
      · intro h
        ext i
        exact congrFun h i
      · rintro rfl
        rfl
    rw [show (List.ofFn fun i => op (B (σ i).val)) = (l.map B).map op by
        simp only [l, List.map_ofFn]; rfl,
      show unop (((l.map B).map op).prod) = prod l by
        rw [MulOpposite.unop_list_prod]
        simp only [List.map_map]; rfl]
    simpa only [hl] using evaluate n l (by simp [l])
      (List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)) (by simp [l]) x hx
  have hz := congrArg (fun y : Rᵐᵒᵖ => x * y.unop) (hid fun i => op (B i.val))
  change x * (MulOpposite.opAddEquiv.symm (∑ σ, c σ • _)) = x * 0 at hz
  simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, mul_zero] at hz
  change (∑ σ, c σ • (x * unop ((List.ofFn fun i => op (B (σ i).val)).prod))) = 0 at hz
  simp only [heval, smul_ite, smul_zero] at hz
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))] at hz
  · simpa [hc] using hz
  · intro σ _ hσ
    simp [hσ]
  · simp

private theorem stronglyPiRegular (hPI : P_51 R) (hRickart : P_72.left R)
    (hC : P_83.left R) : P_45 R := by
  apply (P_45.symmetric_iff R).mpr
  intro t
  let a := t.unop
  obtain ⟨n, hstable⟩ := powerKernel_step hPI hRickart a
  have hstable' (k : ℕ) (x : R) (hx : x * a ^ (n + k) = 0) : x * a ^ n = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      apply hstable
      have hstep : x * a * a ^ (n + k) = 0 := by
        rw [mul_assoc, ← pow_succ']
        exact hx
      simpa only [mul_assoc, ← pow_succ'] using ih (x * a) hstep
  obtain ⟨e, he, hspan⟩ := P_72_left_iff_exists_isIdempotentElem.mp hRickart (a ^ (n + 1))
  have hekill : e * a ^ (n + 1) = 0 :=
    mem_leftAnnihilator_singleton.mp (hspan ▸ Ideal.mem_span_singleton_self e)
  have hreg (x : R) (hx : x * (a ^ (n + 1) + e) = 0) : x = 0 := by
    have hxx : x * a ^ (n + (n + 2)) = 0 := by
      have hh := congrArg (· * a ^ (n + 1)) hx
      simpa only [mul_add, add_mul, mul_assoc, hekill, mul_zero, add_zero, zero_mul,
        ← pow_add, show n + 1 + (n + 1) = n + (n + 2) by omega] using hh
    have hxn : x * a ^ (n + 1) = 0 := by rw [pow_succ, ← mul_assoc, hstable' _ _ hxx, zero_mul]
    have hxe : x * e = 0 := by simpa [mul_add, hxn] using hx
    have hmem := mem_leftAnnihilator_singleton.mpr hxn
    rw [hspan] at hmem
    exact (fixed_of_mem_span he hmem).symm.trans hxe
  obtain ⟨u, hu⟩ := hC _ hreg
  refine ⟨n + 1, op ((↑u⁻¹ : R) * a ^ n), Nat.succ_pos _, ?_⟩
  apply unop_injective
  change a ^ (n + 1) = ((↑u⁻¹ : R) * a ^ n) * a ^ (n + 1 + 1)
  rw [mul_assoc, ← pow_add, show n + (n + 1 + 1) = n + 1 + (n + 1) by omega, pow_add a (n + 1) (n + 1)]
  calc
    a ^ (n + 1) = (↑u⁻¹ : R) * ↑u * a ^ (n + 1) := by rw [Units.inv_mul, one_mul]
    _ = _ := by rw [hu, mul_assoc, add_mul, hekill, add_zero]

/-- In a left Rickart PI ring, left co-Hopfianity is equivalent to strong π-regularity. -/
@[dart_ring_theorem]
theorem T_101653 :
    (P_51 R ∧ P_72.left R ∧ P_83.left R) ↔ (P_51 R ∧ P_72.left R ∧ P_45 R) :=
  ⟨fun ⟨hPI, hR, hC⟩ => ⟨hPI, hR, stronglyPiRegular hPI hR hC⟩,
   fun ⟨hPI, hR, hπ⟩ => ⟨hPI, hR, (T_124 hπ).1⟩⟩

/-- In a right Rickart PI ring, right co-Hopfianity is equivalent to strong π-regularity. -/
theorem T_101653_mirror :
    (P_51 R ∧ P_72.right R ∧ P_83.right R) ↔ (P_51 R ∧ P_72.right R ∧ P_45 R) :=
  ⟨fun ⟨hPI, hR, hC⟩ => ⟨hPI, hR,
      (P_45.symmetric_iff R).mpr (stronglyPiRegular (R := Rᵐᵒᵖ) (P_51.symmetric hPI) hR hC)⟩,
   fun ⟨hPI, hR, hπ⟩ => ⟨hPI, hR, (T_124 hπ).2⟩⟩

end DartLean
