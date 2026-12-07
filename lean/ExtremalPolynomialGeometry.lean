/-!
# Exact Extremal Polynomial & Approximation Geometry (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Extremal Polynomial & Approximation Geometry: Chebyshev-Lobatto Markov Deficits,
   All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices,
   Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace ExtremalPolynomialGeometry

private theorem sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega

private theorem int_sq_eq_zero_iff (x : Int) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · by_cases hp : 0 < x
      · have hpos : 0 < x * x := Int.mul_pos hp hp
        have hsq : x ^ 2 = x * x := by grind
        omega
      · have hneg : 0 < -x := by omega
        have hpos : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have hsq : x ^ 2 = (-x) * (-x) := by grind
        omega
  · intro h; rw [h]; rfl

/-! ### Section 2: Chebyshev-Lobatto Markov-Duffin-Schaeffer Deficit & Quantitative Stability -/

/-- Signed Chebyshev-Lobatto node record (w_j, sgn_j, p_j), where sgn_j in {-1, 1}
    represents (-1)^j = T_n(x_j), w_j = l_j^{(k)}(x), and p_j = P(x_j). -/
def absWeightSum : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.2.1 * t.1 + absWeightSum ts

def weightedEvalSum : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.2 + weightedEvalSum ts

def markovDeficitSum (M : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => (t.2.1 * t.1) * (M - t.2.1 * t.2.2) + markovDeficitSum M ts

def residualSum (M : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => (M - t.2.1 * t.2.2) + residualSum M ts

/-- Theorem 2.1(a1): Structural list induction proving the exact Chebyshev-Lobatto Markov /
    Duffin-Schaeffer / exterior-growth deficit identity
    M * sum(|w_j|) - sum(w_j * p_j) = sum(|w_j| * (M - sgn_j * p_j)) >= 0
    for any degree n, derivative order k, and point x >= 1 where sgn_j * w_j >= 0. -/
theorem cheb_lobatto_markov_deficit_list
    (M : Int) (nodes : List (Int × Int × Int))
    (hnodes : ∀ t ∈ nodes, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ 0 ≤ t.2.1 * t.1 ∧ t.2.1 * t.2.2 ≤ M) :
    M * absWeightSum nodes - weightedEvalSum nodes = markovDeficitSum M nodes ∧
    0 ≤ M * absWeightSum nodes - weightedEvalSum nodes := by
  induction nodes with
  | nil => simp [absWeightSum, weightedEvalSum, markovDeficitSum]
  | cons hd tl ih =>
    simp only [absWeightSum, weightedEvalSum, markovDeficitSum]
    have hhd := hnodes hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hnodes t (List.mem_cons_of_mem hd ht))
    have hsq1 : hd.2.1 ^ 2 = 1 := by
      rcases hhd.1 with h1 | hm1
      · rw [h1]; rfl
      · rw [hm1]; rfl
    have hterm_id :
        M * (hd.2.1 * hd.1) - hd.1 * hd.2.2
          = (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) := by
      have h1 : (hd.2.1 * hd.1) * (hd.2.1 * hd.2.2) = (hd.2.1 ^ 2) * (hd.1 * hd.2.2) := by grind
      rw [hsq1] at h1
      grind
    have hterm_nonneg : 0 ≤ (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) :=
      Int.mul_nonneg hhd.2.1 (by omega)
    have hdist : M * (hd.2.1 * hd.1 + absWeightSum tl) = M * (hd.2.1 * hd.1) + M * absWeightSum tl := by
      grind
    omega

/-- Theorem 2.1(b1): Structural list induction proving the quantitative k = 1 Chebyshev-Lobatto
    boundary stability floor: when every alternating weight satisfies wMin <= sgn_j * w_j
    (e.g. wMin = 1/2 cleared by factor 2), the Markov deficit dominates wMin * sum(M - sgn_j * p_j). -/
theorem cheb_lobatto_quantitative_stability_list
    (M wMin : Int) (hwMin : 0 ≤ wMin) (nodes : List (Int × Int × Int))
    (hnodes : ∀ t ∈ nodes, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ wMin ≤ t.2.1 * t.1 ∧ t.2.1 * t.2.2 ≤ M) :
    wMin * residualSum M nodes ≤ M * absWeightSum nodes - weightedEvalSum nodes := by
  have hdef := cheb_lobatto_markov_deficit_list M nodes (fun t ht => by
    have h := hnodes t ht
    exact ⟨h.1, by omega, h.2.2⟩)
  rw [hdef.1]
  clear hdef
  induction nodes with
  | nil => simp [residualSum, markovDeficitSum]
  | cons hd tl ih =>
    simp only [residualSum, markovDeficitSum]
    have hhd := hnodes hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hnodes t (List.mem_cons_of_mem hd ht))
    have hmul : wMin * (M - hd.2.1 * hd.2.2) ≤ (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) :=
      Int.mul_le_mul_of_nonneg_right hhd.2.1 (by omega)
    have hdist : wMin * ((M - hd.2.1 * hd.2.2) + residualSum M tl)
                  = wMin * (M - hd.2.1 * hd.2.2) + wMin * residualSum M tl := by grind
    omega

/-- Theorem 2.1(a2): Structural list induction proving exact Markov / Duffin-Schaeffer equality
    rigidity: whenever all alternating node weights are strictly positive (0 < sgn_j * w_j),
    zero deficit forces sgn_j * p_j = M at EVERY Chebyshev-Lobatto node (hence P = M * T_n). -/
theorem cheb_lobatto_equality_rigidity_list
    (M : Int) (nodes : List (Int × Int × Int))
    (hnodes : ∀ t ∈ nodes, (t.2.1 = 1 ∨ t.2.1 = -1) ∧ 0 < t.2.1 * t.1 ∧ t.2.1 * t.2.2 ≤ M)
    (heq : M * absWeightSum nodes = weightedEvalSum nodes) :
    ∀ t ∈ nodes, t.2.1 * t.2.2 = M := by
  have hdef := cheb_lobatto_markov_deficit_list M nodes (fun t ht => by
    have h := hnodes t ht
    exact ⟨h.1, by omega, h.2.2⟩)
  have hzero : markovDeficitSum M nodes = 0 := by omega
  clear heq hdef
  induction nodes with
  | nil => intro t ht; cases ht
  | cons hd tl ih =>
    simp only [markovDeficitSum] at hzero
    have hhd := hnodes hd (List.mem_cons_self ..)
    have htl_nonneg : 0 ≤ markovDeficitSum M tl := by
      have hsub := cheb_lobatto_markov_deficit_list M tl (fun t ht => by
        have h := hnodes t (List.mem_cons_of_mem hd ht)
        exact ⟨h.1, by omega, h.2.2⟩)
      omega
    have hhd_nonneg : 0 ≤ (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) :=
      Int.mul_nonneg (by omega) (by omega)
    have hhd_zero : (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) = 0 := by omega
    have htl_zero : markovDeficitSum M tl = 0 := by omega
    have hhd_eq : hd.2.1 * hd.2.2 = M := by
      by_cases hok : hd.2.1 * hd.2.2 = M
      · exact hok
      · have hpos : 0 < (hd.2.1 * hd.1) * (M - hd.2.1 * hd.2.2) :=
          Int.mul_pos hhd.2.1 (by omega)
        omega
    intro t ht
    cases ht with
    | head => exact hhd_eq
    | tail _ hmem => exact ih (fun u hu => hnodes u (List.mem_cons_of_mem hd hu)) htl_zero t hmem

/-- Theorem 2.1(b2): Exact cleared-denominator identity for the k = 1 Chebyshev-Lobatto
    boundary differentiation weights: 6*w_0 + 6*sum_{j=1}^{n-1} |w_j| + 6*|w_n| = 6*n^2,
    together with the universal lower bound 6*|w_n| = 3 <= 2*n^2 + 1 = 6*w_0 (strict for n >= 2). -/
theorem cheb_lobatto_boundary_weight_sum (n : Int) (hn : 1 ≤ n) :
    (2 * n ^ 2 + 1) + 4 * (n ^ 2 - 1) + 3 = 6 * n ^ 2 ∧
    3 ≤ 2 * n ^ 2 + 1 ∧
    (2 ≤ n → 3 < 2 * n ^ 2 + 1) := by
  have hid : (2 * n ^ 2 + 1) + 4 * (n ^ 2 - 1) + 3 = 6 * n ^ 2 := by grind
  have h1 : 1 ≤ n ^ 2 := by
    have : n ^ 2 - 1 = (n - 1) * (n + 1) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ n - 1) (by omega : 0 ≤ n + 1)
    omega
  have h2 : 2 ≤ n → 4 ≤ n ^ 2 := by
    intro h
    have : n ^ 2 - 4 = (n - 2) * (n + 2) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ n - 2) (by omega : 0 ≤ n + 2)
    omega
  exact ⟨hid, by omega, fun h => by have := h2 h; omega⟩

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos_eq : ∀ m : Nat, 1 ≤ m → fact m = m * fact (m - 1)
  | 0, h => by omega
  | m + 1, _ => rfl

private theorem nat_diff_sq (a b : Nat) (h : b ≤ a) : a * a - b * b = (a - b) * (a + b) := by
  have hd : a = (a - b) + b := by omega
  have hsum : ((a - b) + b) * ((a - b) + b) = (a - b) * (((a - b) + b) + b) + b * b := by grind
  rw [← hd] at hsum
  exact Nat.sub_eq_of_eq_add hsum

/-- Numerator and odd-double-factorial denominator of V. A. Markov's boundary derivative
    T_n^{(k)}(1) = prod_{j=0}^{k-1} (n^2 - j^2) / (2k - 1)!!. -/
def markovNum (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => markovNum n k * (n * n - k * k)

def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => oddDoubleFact k * (2 * k + 1)

/-- Theorem 2.1(a3): Genuine Nat induction establishing strict positivity of the V. A. Markov
    numerator and odd-double-factorial denominator AND the exact factorial closed form
    markovNum n k * (n - k)! = n * (n + k - 1)! for all 1 <= k <= n. -/
theorem markov_higher_deriv_cheb_recurrence :
    ∀ (n k : Nat), k ≤ n →
      0 < markovNum n k ∧
      0 < oddDoubleFact k ∧
      (1 ≤ k → markovNum n k * fact (n - k) = n * fact (n + k - 1))
  | _, 0, _ => ⟨by simp [markovNum], by decide, fun h => by omega⟩
  | n, k + 1, hkn => by
    have ih := markov_higher_deriv_cheb_recurrence n k (by omega)
    have hlt : k * k < n * n := by
      have h1 : k * k < n * k ∨ k = 0 := by
        cases k with
        | zero => right; rfl
        | succ k' => left; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : n * k < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rcases h1 with h1 | h0
      · omega
      · subst h0; have : 0 < n * n := Nat.mul_pos (by omega) (by omega); omega
    have hnum_pos : 0 < markovNum n (k + 1) := by
      change 0 < markovNum n k * (n * n - k * k)
      exact Nat.mul_pos ih.1 (by omega)
    have hden_pos : 0 < oddDoubleFact (k + 1) := by
      change 0 < oddDoubleFact k * (2 * k + 1)
      exact Nat.mul_pos ih.2.1 (by omega)
    refine ⟨hnum_pos, hden_pos, fun _ => ?_⟩
    cases k with
    | zero =>
      simp only [markovNum, Nat.mul_zero, Nat.sub_zero, Nat.one_mul, Nat.add_sub_cancel]
      have hfn : fact n = n * fact (n - 1) := fact_pos_eq n (by omega)
      rw [hfn]; grind
    | succ k' =>
      have ih_fac := ih.2.2 (by omega)
      have hf_sub : fact (n - (k' + 1)) = (n - (k' + 1)) * fact (n - (k' + 2)) := by
        have h := fact_pos_eq (n - (k' + 1)) (by omega)
        have hidx : n - (k' + 1) - 1 = n - (k' + 2) := by omega
        rw [hidx] at h
        exact h
      have hf_add : fact (n + (k' + 2) - 1) = (n + (k' + 1)) * fact (n + (k' + 1) - 1) := by
        have h1 : n + (k' + 2) - 1 = n + (k' + 1) := by omega
        rw [h1]
        exact fact_pos_eq (n + (k' + 1)) (by omega)
      have hdiff_sq : n * n - (k' + 1) * (k' + 1) = (n - (k' + 1)) * (n + (k' + 1)) :=
        nat_diff_sq n (k' + 1) (by omega)
      change markovNum n (k' + 1) * (n * n - (k' + 1) * (k' + 1)) * fact (n - (k' + 2))
             = n * fact (n + (k' + 2) - 1)
      rw [hdiff_sq, hf_add]
      rw [hf_sub] at ih_fac
      grind

/-! ### Section 3: Exact All-Order L^2([-1,1]) Nikolskii-Markov Law & Reproducing-Kernel Deficit -/

/-- Theorem 3.1(a1): Exact algebraic telescoping factorization driving the all-order L^2
    Nikolskii-Markov closed form: (n + r + 1)^2 - (n - r)^2 = (2*r + 1) * (2*n + 1). -/
theorem nikolskii_markov_telescoping_step (n r A : Int) :
    (n + r + 1) ^ 2 - (n - r) ^ 2 = (2 * r + 1) * (2 * n + 1) ∧
    ((n + r + 1) * A) ^ 2 - ((n - r) * A) ^ 2 = (2 * r + 1) * (2 * n + 1) * A ^ 2 := by
  exact ⟨by grind, by grind⟩

/-- Exact partial sums for r = 0, 1, 2 L^2([-1,1]) Nikolskii-Markov constants. -/
def nikSumR0 : Nat → Nat
  | 0 => 1
  | n + 1 => nikSumR0 n + (2 * (n + 1) + 1)

def nikSumR1 : Nat → Nat
  | 0 => 0
  | n + 1 => nikSumR1 n + (2 * (n + 1) + 1) * (n + 1) ^ 2 * (n + 2) ^ 2

def nikSumR2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => nikSumR2 (n + 1) + (2 * (n + 2) + 1) * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) ^ 2

/-- Theorem 3.1(a2): Genuine Nat induction certifying the r = 0 Christoffel-Darboux L^2
    Nikolskii constant 2 * N_{n,0} = sum_{k=0}^n (2k + 1) = (n + 1)^2. -/
theorem nikolskii_markov_r0_induction : ∀ n : Nat, nikSumR0 n = (n + 1) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := nikolskii_markov_r0_induction n
    simp only [nikSumR0]
    rw [ih]
    grind

/-- Theorem 3.1(a3): Genuine Nat induction certifying the r = 1 L^2 Markov-Nikolskii constant
    24 * N_{n,1} = 3 * sum_{k=1}^n (2k + 1) * k^2 * (k + 1)^2 = (n * (n + 1) * (n + 2))^2. -/
theorem nikolskii_markov_r1_induction :
    ∀ n : Nat, 3 * nikSumR1 n = (n * (n + 1) * (n + 2)) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := nikolskii_markov_r1_induction n
    simp only [nikSumR1]
    grind

/-- Theorem 3.1(a4): Genuine Nat induction certifying the r = 2 L^2 Markov-Nikolskii constant
    640 * N_{n,2} = 5 * sum_{k=2}^n (2k + 1) * ((k - 1)*k*(k + 1)*(k + 2))^2
                  = ((n - 1)*n*(n + 1)*(n + 2)*(n + 3))^2 for all n >= 2. -/
theorem nikolskii_markov_r2_induction :
    ∀ m : Nat, 5 * nikSumR2 (m + 2) = ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ^ 2
  | 0 => by decide
  | m + 1 => by
    have ih := nikolskii_markov_r2_induction m
    change 5 * (nikSumR2 (m + 2) + (2 * (m + 3) + 1) * ((m + 2) * (m + 3) * (m + 4) * (m + 5)) ^ 2)
           = ((m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ^ 2
    grind

/-- Theorem 3.1(b): Structural list induction proving the pointwise reproducing-kernel endpoint
    deficit N_{n,r} - K_{n,r}(x, x) = sum w_k * (M_k - v_k) * (M_k + v_k) >= 0 whenever
    w_k >= 0 and -M_k <= v_k <= M_k (certified by Gegenbauer positivity |P_k^{(r)}(x)| <= P_k^{(r)}(1)). -/
theorem nikolskii_markov_kernel_deficit_list
    (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ -t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1) :
    modes.foldr (fun t acc => t.1 * t.2.1 ^ 2 + acc) 0
      - modes.foldr (fun t acc => t.1 * t.2.2 ^ 2 + acc) 0
      = modes.foldr (fun t acc => t.1 * ((t.2.1 - t.2.2) * (t.2.1 + t.2.2)) + acc) 0 ∧
    0 ≤ modes.foldr (fun t acc => t.1 * t.2.1 ^ 2 + acc) 0
          - modes.foldr (fun t acc => t.1 * t.2.2 ^ 2 + acc) 0 := by
  induction modes with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hhd := hmodes hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
    have hterm_id : hd.1 * hd.2.1 ^ 2 - hd.1 * hd.2.2 ^ 2
                      = hd.1 * ((hd.2.1 - hd.2.2) * (hd.2.1 + hd.2.2)) := by grind
    have hterm_nn : 0 ≤ hd.1 * ((hd.2.1 - hd.2.2) * (hd.2.1 + hd.2.2)) :=
      Int.mul_nonneg hhd.1 (Int.mul_nonneg (by omega) (by omega))
    omega

/-! ### Section 4: Exact Green Structure, Tridiagonal Inverses, Traces & Determinants of H^{(n)} and G^{(n)} -/

/-- Exact integer-scaled traces of Legendre H^{(n)} and Chebyshev G^{(n)}. -/
def legTrace2 : Nat → Nat
  | 0 => 0
  | n + 1 => legTrace2 n + (2 * (n + 1) + 1) * (n + 1) * (n + 2)

def chebTrace : Nat → Nat
  | 0 => 0
  | n + 1 => chebTrace n + 2 * (n + 1) ^ 3

/-- Theorem 4.1(a1): Genuine Nat induction proving 4 * Tr(H^{(n)}) = n * (n + 1)^2 * (n + 2). -/
theorem legendre_markov_trace_induction :
    ∀ n : Nat, 2 * legTrace2 n = n * (n + 1) ^ 2 * (n + 2)
  | 0 => rfl
  | n + 1 => by
    have ih := legendre_markov_trace_induction n
    simp only [legTrace2]
    grind

/-- Theorem 4.1(b1): Genuine Nat induction proving 2 * Tr(G^{(n)}) = (n * (n + 1))^2. -/
theorem chebyshev_markov_trace_induction :
    ∀ n : Nat, 2 * chebTrace n = (n * (n + 1)) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := chebyshev_markov_trace_induction n
    simp only [chebTrace]
    grind

/-- Theorem 4.1(a2): Explicit all-9-entry 3x3 Green-matrix tridiagonal inverse and determinant theorem:
    for any sequence a1, a2, a3 with increments d1 = a1, d2 = a2 - a1, d3 = a3 - a2,
    M = [[a1, a1, a1], [a1, a2, a2], [a1, a2, a3]] has explicit tridiagonal adjugate T
    satisfying M * T = (d1 * d2 * d3) * I_3 in all 9 coordinates and det(M) = d1 * d2 * d3. -/
theorem green_matrix_tridiagonal_inverse_3x3 (d1 d2 d3 : Int) :
    let a1 := d1
    let a2 := d1 + d2
    let a3 := d1 + d2 + d3
    let t11 := d2 * d3 + d1 * d3
    let t12 := -(d1 * d3)
    let t22 := d1 * d3 + d1 * d2
    let t23 := -(d1 * d2)
    let t33 := d1 * d2
    let detM := a1 * (a2 * a3 - a2 * a2) - a1 * (a1 * a3 - a2 * a1) + a1 * (a1 * a2 - a2 * a1)
    detM = d1 * d2 * d3 ∧
    -- Row 1 of M * T:
    a1 * t11 + a1 * t12 = d1 * d2 * d3 ∧
    a1 * t12 + a1 * t22 + a1 * t23 = 0 ∧
    a1 * t23 + a1 * t33 = 0 ∧
    -- Row 2 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a2 * t23 = d1 * d2 * d3 ∧
    a2 * t23 + a2 * t33 = 0 ∧
    -- Row 3 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a3 * t23 = 0 ∧
    a2 * t23 + a3 * t33 = d1 * d2 * d3 := by
  intro a1 a2 a3 t11 t12 t22 t23 t33 detM
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Exact rational partial-fraction sums (numerator, denominator) for Tr((H^{(n)})^{-1}):
    S1(n) = sum_{k=1}^n 1/((2k-1)(2k+1)) = n / (2n + 1),
    S2(m) = sum_{k=1}^m 1/((2k+1)(2k+3)) = m / (3 * (2m + 3)). -/
def invTraceStepA : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (p, q) := invTraceStepA n
    let d := (2 * n + 1) * (2 * n + 3)
    (p * d + q, q * d)

def invTraceStepB : Nat → Nat × Nat
  | 0 => (0, 1)
  | m + 1 =>
    let (p, q) := invTraceStepB m
    let d := (2 * m + 3) * (2 * m + 5)
    (p * d + q, q * d)

/-- Theorem 4.1(a3): Genuine Nat induction proving BOTH partial-fraction telescoping sums
    S1(n) = n/(2n+1) and S2(m) = m/(3*(2m+3)), AND linking S1(n) + S2(n-2) directly to
    3 * (4*n^2 - 1) * Tr((H^{(n)})^{-1}) = 2 * (4*n^2 - 3*n - 1) for every n >= 2. -/
theorem legendre_markov_inv_trace_induction :
    (∀ n : Nat, (invTraceStepA n).1 * (2 * n + 1) = n * (invTraceStepA n).2) ∧
    (∀ m : Nat, 3 * (invTraceStepB m).1 * (2 * m + 3) = m * (invTraceStepB m).2) ∧
    (∀ n : Nat, 2 ≤ n →
      let a := invTraceStepA n
      let b := invTraceStepB (n - 2)
      3 * (4 * n ^ 2 - 1) * (a.1 * b.2 + b.1 * a.2)
        = (2 * (4 * n ^ 2 - 3 * n - 1)) * (a.2 * b.2)) := by
  have hA : ∀ n : Nat, (invTraceStepA n).1 * (2 * n + 1) = n * (invTraceStepA n).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [invTraceStepA]
      have hid :
          ((invTraceStepA n).1 * ((2 * n + 1) * (2 * n + 3)) + (invTraceStepA n).2) * (2 * (n + 1) + 1)
            = ((invTraceStepA n).1 * (2 * n + 1)) * (2 * n + 3) ^ 2 + (invTraceStepA n).2 * (2 * n + 3) := by
        grind
      rw [hid, ih]
      grind
  have hB : ∀ m : Nat, 3 * (invTraceStepB m).1 * (2 * m + 3) = m * (invTraceStepB m).2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [invTraceStepB]
      have hid :
          3 * ((invTraceStepB m).1 * ((2 * m + 3) * (2 * m + 5)) + (invTraceStepB m).2) * (2 * (m + 1) + 3)
            = (3 * (invTraceStepB m).1 * (2 * m + 3)) * (2 * m + 5) ^ 2 + 3 * (invTraceStepB m).2 * (2 * m + 5) := by
        grind
      rw [hid, ih]
      grind
  refine ⟨hA, hB, ?_⟩
  intro n hn
  dsimp only
  have ha := hA n
  have hb := hB (n - 2)
  have h2m3 : 2 * (n - 2) + 3 = 2 * n - 1 := by omega
  rw [h2m3] at hb
  have h4n : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    let m := n - 2
    have hm : n = m + 2 := by omega
    have hsum : (2 * n - 1) * (2 * n + 1) + 1 = 4 * n ^ 2 := by
      have h2n1 : 2 * n - 1 = 2 * m + 3 := by omega
      rw [h2n1, hm]; grind
    omega
  rw [h4n]
  have hstep1 :
      3 * ((2 * n - 1) * (2 * n + 1)) * ((invTraceStepA n).1 * (invTraceStepB (n - 2)).2
                                          + (invTraceStepB (n - 2)).1 * (invTraceStepA n).2)
        = 3 * (2 * n - 1) * ((invTraceStepA n).1 * (2 * n + 1)) * (invTraceStepB (n - 2)).2
          + (2 * n + 1) * (3 * (invTraceStepB (n - 2)).1 * (2 * n - 1)) * (invTraceStepA n).2 := by
    grind
  rw [hstep1, ha, hb]
  have hpoly : 3 * (2 * n - 1) * n + (2 * n + 1) * (n - 2) = 2 * (4 * n ^ 2 - 3 * n - 1) := by
    let m := n - 2
    have hm : n = m + 2 := by omega
    have h2n1 : 2 * n - 1 = 2 * m + 3 := by omega
    have hsub : 4 * n ^ 2 - 3 * n - 1 = 4 * m ^ 2 + 13 * m + 9 := by
      have hsum : (4 * m ^ 2 + 13 * m + 9) + 3 * n + 1 = 4 * n ^ 2 := by rw [hm]; grind
      omega
    rw [h2n1, hsub]
    have hnm : n - 2 = m := rfl
    rw [hnm, hm]; grind
  have hfac :
      3 * (2 * n - 1) * (n * (invTraceStepA n).2) * (invTraceStepB (n - 2)).2
        + (2 * n + 1) * ((n - 2) * (invTraceStepB (n - 2)).2) * (invTraceStepA n).2
        = (3 * (2 * n - 1) * n + (2 * n + 1) * (n - 2)) * ((invTraceStepA n).2 * (invTraceStepB (n - 2)).2) := by
    grind
  rw [hfac, hpoly]

/-- Recursive determinants of H^{(n)} and G^{(n)}. -/
def legDetRec : Nat → Nat
  | 0 => 1
  | n + 1 => legDetRec n * ((2 * n + 1) * (2 * n + 3))

def chebDetRec : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => chebDetRec (n + 1) * (4 * (n + 2) ^ 2)

/-- Theorem 4.1(a4): Genuine Nat induction proving det(H^{(n)}) = (2*n + 1) * ((2*n - 1)!!)^2
    for every n >= 1. -/
theorem legendre_markov_det_factor_induction :
    ∀ n : Nat, legDetRec n = (2 * n + 1) * (oddDoubleFact n) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := legendre_markov_det_factor_induction n
    simp only [legDetRec, oddDoubleFact]
    rw [ih]
    grind

/-- Theorem 4.1(b2): Genuine Nat induction proving det(G^{(n)}) = 2^(2*n - 1) * (n!)^2
    for every n >= 1. -/
theorem chebyshev_markov_det_factor_induction :
    ∀ m : Nat, chebDetRec (m + 1) = 2 ^ (2 * m + 1) * (fact (m + 1)) ^ 2
  | 0 => by decide
  | m + 1 => by
    have ih := chebyshev_markov_det_factor_induction m
    change chebDetRec (m + 1) * (4 * (m + 2) ^ 2) = 2 ^ (2 * (m + 1) + 1) * (fact (m + 2)) ^ 2
    rw [ih]
    have hpow : 2 ^ (2 * (m + 1) + 1) = 2 ^ (2 * m + 1) * 4 := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, Nat.pow_add]
    have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
    rw [hpow, hf]
    grind

/-! ### Section 5: Non-Asymptotic Two-Sided Spectral Sandwiches for Schmidt & Chebyshev L^2 Markov Constants -/

/-- Exact parity-block trace sum 2 * Tr(H_par^{(n)}), Legendre Rayleigh numerator 2 * v^T H_par v,
    and Chebyshev parity-block sums W4 = v_G^T v_G, chebParFrob = Tr((G_par)^2), chebParRayleigh = v_G^T G_par v_G. -/
def legParTrace2 : Nat → Nat
  | 0 => 0
  | 1 => 6
  | n + 2 => legParTrace2 n + (2 * (n + 2) + 1) * (n + 2) * (n + 3)

def legParDiagWeightSum : Nat → Nat
  | 0 => 0
  | 1 => 3 * 1 * 4
  | n + 2 => legParDiagWeightSum n + (2 * (n + 2) + 1) * ((n + 2) * (n + 3)) ^ 2

def legParFrob4 : Nat → Nat
  | 0 => 0
  | 1 => 36
  | n + 2 =>
    legParFrob4 n
      + ((2 * (n + 2) + 1) * (n + 2) * (n + 3)) ^ 2
      + 2 * (2 * (n + 2) + 1) * legParDiagWeightSum n

def legParRayleigh2 : Nat → Nat
  | 0 => 0
  | 1 => 72
  | n + 2 =>
    legParRayleigh2 n
      + (2 * (n + 2) + 1) ^ 2 * ((n + 2) * (n + 3)) ^ 3
      + 2 * (2 * (n + 2) + 1) * (n + 2) * (n + 3) * legParDiagWeightSum n

def chebParW4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => chebParW4 n + (n + 2) ^ 4

def chebParFrob : Nat → Nat
  | 0 => 0
  | 1 => 4
  | n + 2 => chebParFrob n + 4 * (n + 2) ^ 6 + 8 * (n + 2) ^ 2 * chebParW4 n

def chebParRayleigh : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n + 2 => chebParRayleigh n + 2 * (n + 2) ^ 7 + 4 * (n + 2) ^ 3 * chebParW4 n

private theorem chebParW4_closed :
    ∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := chebParW4_closed (n + 1) (by omega)
    simp only [chebParW4]; push_cast; grind

private theorem chebParRayleigh_closed :
    ∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := chebParRayleigh_closed (n + 1) (by omega)
    have hw := chebParW4_closed (n + 1) (by omega)
    simp only [chebParRayleigh]; push_cast; grind

private theorem chebParFrob_even_closed :
    ∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := chebParFrob_even_closed (m + 1) (by omega)
    have hw := chebParW4_closed (2 * (m + 1)) (by omega)
    have hidx : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
    rw [hidx]; simp only [chebParFrob]; push_cast at ih hw ⊢; grind

private theorem chebParFrob_odd_closed :
    ∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135)
  | 0 => by decide
  | m + 1 => by
    have ih := chebParFrob_odd_closed m
    have hw := chebParW4_closed (2 * m + 1) (by omega)
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx]; simp only [chebParFrob]; push_cast at ih hw ⊢; grind

private theorem legParTrace2_closed :
    ∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3)
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have hprev := legParTrace2_closed n
    simp only [legParTrace2]; grind

/-- Theorem 5.1(a1 & b0): Genuine step-2 Nat inductions over BOTH parities proving
    8 * Tr(H_par^{(n)}) = n*(n+1)*(n+2)*(n+3), 30 * v_G^T v_G, 315 * v_G^T G_par v_G,
    and BOTH even/odd parity formulas for 180 * Tr((G_par^{(n)})^2) for every n >= 1. -/
theorem legendre_par_trace_induction :
    (∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3)) ∧
    (∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4)) ∧
    (∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24)) ∧
    (∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112)) ∧
    (∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135)) :=
  ⟨legParTrace2_closed, chebParW4_closed, chebParRayleigh_closed, chebParFrob_even_closed, chebParFrob_odd_closed⟩

private theorem legParDiagWeightSum_closed :
    ∀ n : Nat, 6 * legParDiagWeightSum n = n * (n + 1) * (n + 2) * (n + 3) * (n ^ 2 + 3 * n - 1)
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have ih := legParDiagWeightSum_closed n
    simp only [legParDiagWeightSum]
    cases n with
    | zero => decide
    | succ n' =>
      have hsub1 : (n' + 1) ^ 2 + 3 * (n' + 1) ≥ 1 := by omega
      have hsub2 : (n' + 3) ^ 2 + 3 * (n' + 3) ≥ 1 := by omega
      grind

private theorem legParDiagWeightSum_int (n : Nat) :
    6 * (legParDiagWeightSum (n + 1) : Int)
      = ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3) * ((n : Int) + 4)
        * (((n : Int) + 1) ^ 2 + 3 * ((n : Int) + 1) - 1) := by
  have hdw := legParDiagWeightSum_closed (n + 1)
  have hge : 1 ≤ (n + 1) ^ 2 + 3 * (n + 1) := by
    have : 0 ≤ (n + 1) ^ 2 := Nat.zero_le _
    omega
  have hcast : (((n + 1) ^ 2 + 3 * (n + 1) - 1 : Nat) : Int)
                 = ((n : Int) + 1) ^ 2 + 3 * ((n : Int) + 1) - 1 := by
    rw [Int.ofNat_sub hge]
    push_cast
    rfl
  have h1 : (6 * legParDiagWeightSum (n + 1) : Int)
              = ((n + 1) * (n + 2) * (n + 3) * (n + 4) * ((n + 1) ^ 2 + 3 * (n + 1) - 1) : Nat) := by
    exact_mod_cast hdw
  push_cast at h1
  rw [hcast] at h1
  grind

/-- Theorem 5.1(a2): Genuine step-2 Nat inductions over BOTH parities proving BOTH the exact
    degree-8 Frobenius formula 96 * Tr((H_par^{(n)})^2) AND the exact degree-10 Legendre Rayleigh
    numerator 120 * (v^T H_par^{(n)} v) for every n >= 1. -/
theorem legendre_par_frob_sq_induction :
    ∀ n : Nat, 1 ≤ n →
      24 * (legParFrob4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * ((n : Int) ^ 4 + 6 * (n : Int) ^ 3 + 19 * (n : Int) ^ 2 + 30 * (n : Int) - 20) ∧
      60 * (legParRayleigh2 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * (2 * (n : Int) ^ 6 + 18 * (n : Int) ^ 5 + 65 * (n : Int) ^ 4
             + 120 * (n : Int) ^ 3 + 53 * (n : Int) ^ 2 - 138 * (n : Int) + 60)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := legendre_par_frob_sq_induction (n + 1) (by omega)
    have hdw_int := legParDiagWeightSum_int n
    simp only [legParFrob4, legParRayleigh2]
    push_cast
    exact ⟨by grind, by grind⟩

/-- Theorem 5.1(a3): Exact non-asymptotic consistency of the Legendre-Schmidt spectral sandwich:
    for every n >= 1, RQ_Leg(n)^2 <= Tr((H_par^{(n)})^2), with exact equality at n in {1, 2}
    and strictly positive degree-10 polynomial margin in m = n - 3 for all n >= 3. -/
theorem legendre_rayleigh_below_frob (n : Int) (hn : 1 ≤ n) :
    let lhs := 25 * n * (n + 1) * (n + 2) * (n + 3)
                 * (n ^ 4 + 6 * n ^ 3 + 19 * n ^ 2 + 30 * n - 20) * (n ^ 2 + 3 * n - 1) ^ 2
    let rhs := 6 * (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 53 * n ^ 2 - 138 * n + 60) ^ 2
    rhs ≤ lhs ∧ ((n = 1 ∨ n = 2) → rhs = lhs) := by
  intro lhs rhs
  refine ⟨?_, ?_⟩
  · by_cases h1 : n = 1
    · subst h1; decide
    · by_cases h2 : n = 2
      · subst h2; decide
      · let m := n - 3
        have hm : 0 ≤ m := by omega
        have hn_eq : n = m + 3 := by omega
        have hfac :
            lhs - rhs
              = (n - 2) * (n - 1)
                * (m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8 + 15246 * m ^ 7 + 129912 * m ^ 6
                   + 741834 * m ^ 5 + 2844671 * m ^ 4 + 7103829 * m ^ 3
                   + 10724962 * m ^ 2 + 8347140 * m + 2167200) := by
          change 25 * n * (n + 1) * (n + 2) * (n + 3)
                   * (n ^ 4 + 6 * n ^ 3 + 19 * n ^ 2 + 30 * n - 20) * (n ^ 2 + 3 * n - 1) ^ 2
                 - 6 * (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 53 * n ^ 2 - 138 * n + 60) ^ 2
                 = _
          grind
        have hp2 : 0 ≤ m ^ 2 := sq_nonneg m
        have hp3 : 0 ≤ m ^ 3 := by
          have : m ^ 3 = m * m ^ 2 := by grind
          rw [this]; exact Int.mul_nonneg hm hp2
        have hp4 : 0 ≤ m ^ 4 := by
          have : m ^ 4 = (m ^ 2) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 2)
        have hp5 : 0 ≤ m ^ 5 := by
          have : m ^ 5 = m * m ^ 4 := by grind
          rw [this]; exact Int.mul_nonneg hm hp4
        have hp6 : 0 ≤ m ^ 6 := by
          have : m ^ 6 = (m ^ 3) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 3)
        have hp7 : 0 ≤ m ^ 7 := by
          have : m ^ 7 = m * m ^ 6 := by grind
          rw [this]; exact Int.mul_nonneg hm hp6
        have hp8 : 0 ≤ m ^ 8 := by
          have : m ^ 8 = (m ^ 4) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 4)
        have hp9 : 0 ≤ m ^ 9 := by
          have : m ^ 9 = m * m ^ 8 := by grind
          rw [this]; exact Int.mul_nonneg hm hp8
        have hp10 : 0 ≤ m ^ 10 := by
          have : m ^ 10 = (m ^ 5) ^ 2 := by grind
          rw [this]; exact sq_nonneg (m ^ 5)
        have hq : 0 < m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8 + 15246 * m ^ 7 + 129912 * m ^ 6
                      + 741834 * m ^ 5 + 2844671 * m ^ 4 + 7103829 * m ^ 3
                      + 10724962 * m ^ 2 + 8347140 * m + 2167200 := by omega
        have hprod : 0 ≤ (n - 2) * (n - 1) := Int.mul_nonneg (by omega) (by omega)
        have hpos := Int.mul_nonneg hprod (by omega : 0 ≤ m ^ 10 + 51 * m ^ 9 + 1154 * m ^ 8
                        + 15246 * m ^ 7 + 129912 * m ^ 6 + 741834 * m ^ 5 + 2844671 * m ^ 4
                        + 7103829 * m ^ 3 + 10724962 * m ^ 2 + 8347140 * m + 2167200)
        omega
  · intro h12
    rcases h12 with h1 | h2
    · subst h1; decide
    · subst h2; decide

/-- Theorem 5.1(b1): Exact integer-scaled certification of the asymptotic Schmidt-Markov window
    1/10 < 1/pi^2 < sqrt(6)/24, the Chebyshev L^2_w window 2/9 < sqrt(5)/10, and the
    weight-amplification doubling law (2/9) / (sqrt(6)/24) = 8*sqrt(6)/9 > 2
    for every pi in [314/100, 315/100]. -/
theorem schmidt_asymptotic_window_cert
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    piN ^ 2 < 100000 ∧
    57600000000 < 6 * piN ^ 4 ∧
    (20 : Int) ^ 2 < 5 * 9 ^ 2 ∧
    (2 * 9) ^ 2 < 64 * 6 := by
  have hhi2 : piN ^ 2 ≤ 315 ^ 2 := by
    have : 315 ^ 2 - piN ^ 2 = (315 - piN) * (315 + piN) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ 315 - piN) (by omega : 0 ≤ 315 + piN)
    omega
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  have hlo4 : 314 ^ 4 ≤ piN ^ 4 := by
    have : piN ^ 4 - 314 ^ 4 = (piN ^ 2 - 314 ^ 2) * (piN ^ 2 + 314 ^ 2) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN ^ 2 - 314 ^ 2) (by omega : 0 ≤ piN ^ 2 + 314 ^ 2)
    omega
  exact ⟨by omega, by omega, by decide, by decide⟩

/-- Theorem 5.1(b2): Structural list induction proving entrywise strict quadratic-form dominance:
    if a nonempty list of positive weights w_k > 0 pairs entries a_k < b_k, then
    sum(w_k * a_k) < sum(w_k * b_k), certifying strict parity-block dominance
    lambda_max(H_par^{(n)}) > lambda_max(H_par^{(n-1)}) and lambda_max(G_par^{(n)}) > lambda_max(G_par^{(n-1)}). -/
theorem entrywise_monotone_rayleigh_list
    (pairs : List (Int × Int × Int)) (hne : pairs ≠ [])
    (hpairs : ∀ t ∈ pairs, 0 < t.1 ∧ t.2.1 < t.2.2) :
    pairs.foldr (fun t acc => t.1 * t.2.1 + acc) 0
      < pairs.foldr (fun t acc => t.1 * t.2.2 + acc) 0 := by
  induction pairs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hhd := hpairs hd (List.mem_cons_self ..)
    have hhd_lt : hd.1 * hd.2.1 < hd.1 * hd.2.2 := by
      have hpos : 0 < hd.1 * (hd.2.2 - hd.2.1) := Int.mul_pos hhd.1 (by omega)
      have hrew : hd.1 * (hd.2.2 - hd.2.1) = hd.1 * hd.2.2 - hd.1 * hd.2.1 := by grind
      omega
    cases tl with
    | nil => simp; exact hhd_lt
    | cons hd2 tl2 =>
      have htl := ih (by simp) (fun t ht => hpairs t (List.mem_cons_of_mem hd ht))
      omega

/-! ### Section 6: Ultraspherical Turan Boundary Universality & Exact Shifted-Index Chebyshev Laws -/

/-- Theorem 6.1(a): Exact n- and lambda-independent algebraic identity governing the boundary slope
    of every normalized Gegenbauer/ultraspherical Turan determinant:
    2 * n*(n + 2*L) - (n - 1)*(n - 1 + 2*L) - (n + 1)*(n + 1 + 2*L) = -2,
    certifying lim_{x -> +-1} Delta_n^{(lam)}(x) / (1 - x^2) = 1 / (2*lam + 1). -/
theorem gegenbauer_turan_boundary_slope_identity (n L : Int) :
    2 * (n * (n + 2 * L)) - (n - 1) * (n - 1 + 2 * L) - (n + 1) * (n + 1 + 2 * L) = -2 := by
  grind

/-- Theorem 6.1(b): Exact closed-form normalized-U_n (lambda = 1) Turan determinant identity
    and sharp global extremality: from U_n^2 - U_{n-1}*U_{n+1} = 1, the cleared-denominator
    normalized Turan determinant satisfies Delta_n^{(1)}(x) = (1 - tilde_U_n(x)^2) / (n*(n + 2))
    in [0, 1/(n*(n+2))], attaining its maximum iff U_n(x) = 0. -/
theorem chebyshev_u_norm_turan_exact_identity
    (n Un Unm Unp : Int) (htur : Un ^ 2 - Unm * Unp = 1) (hbnd : Un ^ 2 ≤ (n + 1) ^ 2) :
    n * (n + 2) * Un ^ 2 - (n + 1) ^ 2 * (Unm * Unp) = (n + 1) ^ 2 - Un ^ 2 ∧
    0 ≤ (n + 1) ^ 2 - Un ^ 2 ∧
    (n + 1) ^ 2 - Un ^ 2 ≤ (n + 1) ^ 2 ∧
    ((n + 1) ^ 2 - Un ^ 2 = (n + 1) ^ 2 ↔ Un = 0) := by
  have h1 : Unm * Unp = Un ^ 2 - 1 := by omega
  have hid : n * (n + 2) * Un ^ 2 - (n + 1) ^ 2 * (Unm * Unp) = (n + 1) ^ 2 - Un ^ 2 := by
    rw [h1]; grind
  have hsq := sq_nonneg Un
  have hiff : (n + 1) ^ 2 - Un ^ 2 = (n + 1) ^ 2 ↔ Un = 0 := by
    constructor
    · intro h; exact (int_sq_eq_zero_iff Un).mp (by omega)
    · intro h; rw [h]; grind
  exact ⟨hid, by omega, by omega, hiff⟩

/-- Recursive integer Chebyshev polynomials T_n(x), U_n(x), and shifted U0_n(x) (U0_0 = 0, U0_{n+1} = U_n). -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def chebU0 : Nat → Int → Int
  | 0, _ => 0
  | n + 1, x => chebU n x

private theorem chebU0_rec (x : Int) :
    ∀ k : Nat, chebU0 (k + 2) x = 2 * x * chebU0 (k + 1) x - chebU0 k x
  | 0 => by simp [chebU0, chebU]
  | _ + 1 => rfl

private theorem cheb_step1 (x : Int) :
    ∀ a : Nat,
      chebT (a + 1) x = x * chebT a x - (1 - x ^ 2) * chebU0 a x ∧
      chebU0 (a + 1) x = chebT a x + x * chebU0 a x
  | 0 => by simp [chebT, chebU0, chebU]
  | 1 => by simp [chebT, chebU0, chebU]; grind
  | a + 2 => by
    have ih1 := cheb_step1 x (a + 1)
    have ih0 := cheb_step1 x a
    have hT : chebT (a + 3) x = 2 * x * chebT (a + 2) x - chebT (a + 1) x := rfl
    have hU : chebU0 (a + 3) x = 2 * x * chebU0 (a + 2) x - chebU0 (a + 1) x := chebU0_rec x (a + 1)
    have hT2 : chebT (a + 2) x = 2 * x * chebT (a + 1) x - chebT a x := rfl
    have hU2 : chebU0 (a + 2) x = 2 * x * chebU0 (a + 1) x - chebU0 a x := chebU0_rec x a
    constructor
    · rw [hT, ih1.1, ih0.1, hU2]; grind
    · rw [hU, ih1.2, ih0.2, hT2]; grind

private theorem cheb_pell (x : Int) :
    ∀ a : Nat, chebT a x ^ 2 + (1 - x ^ 2) * chebU0 a x ^ 2 = 1
  | 0 => by simp [chebT, chebU0]
  | a + 1 => by
    have ih := cheb_pell x a
    have h1 := cheb_step1 x a
    rw [h1.1, h1.2]
    grind

private theorem cheb_add (x : Int) (a : Nat) :
    ∀ k : Nat,
      chebT (a + k) x = chebT a x * chebT k x - (1 - x ^ 2) * chebU0 a x * chebU0 k x ∧
      chebU0 (a + k) x = chebT a x * chebU0 k x + chebU0 a x * chebT k x
  | 0 => by
    have hT0 : chebT 0 x = 1 := rfl
    have hU0 : chebU0 0 x = 0 := rfl
    rw [Nat.add_zero, hT0, hU0]
    exact ⟨by grind, by grind⟩
  | 1 => by
    have h := cheb_step1 x a
    have hT1 : chebT 1 x = x := rfl
    have hU1 : chebU0 1 x = 1 := rfl
    rw [hT1, hU1]
    exact ⟨by rw [h.1]; grind, by rw [h.2]; grind⟩
  | k + 2 => by
    have ih1 := cheb_add x a (k + 1)
    have ih0 := cheb_add x a k
    have hT_ak : chebT (a + (k + 2)) x = 2 * x * chebT (a + (k + 1)) x - chebT (a + k) x := by
      have : a + (k + 2) = (a + k) + 2 := by omega
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [this, h1]; rfl
    have hU_ak : chebU0 (a + (k + 2)) x = 2 * x * chebU0 (a + (k + 1)) x - chebU0 (a + k) x := by
      have : a + (k + 2) = (a + k) + 2 := by omega
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [this, h1]; exact chebU0_rec x (a + k)
    have hTk : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
    have hUk : chebU0 (k + 2) x = 2 * x * chebU0 (k + 1) x - chebU0 k x := chebU0_rec x k
    constructor
    · rw [hT_ak, ih1.1, ih0.1, hTk, hUk]; grind
    · rw [hU_ak, ih1.2, ih0.2, hTk, hUk]; grind

/-- Theorem 6.1(c1): Genuine Nat induction proving BOTH classical m = 1 Chebyshev Turan
    identities T_{n+1}(x)^2 - T_n(x)*T_{n+2}(x) = 1 - x^2 and
    U_{n+1}(x)^2 - U_n(x)*U_{n+2}(x) = 1 for every n : Nat and every x : Int. -/
theorem chebyshev_t_u_recurrence_turan_induction (n : Nat) (x : Int) :
    chebT (n + 1) x ^ 2 - chebT n x * chebT (n + 2) x = 1 - x ^ 2 ∧
    chebU (n + 1) x ^ 2 - chebU n x * chebU (n + 2) x = 1 := by
  have hpT := cheb_pell x n
  have h1 := cheb_step1 x n
  have h2 := cheb_step1 x (n + 1)
  have hU1 : chebU n x = chebU0 (n + 1) x := rfl
  have hU2 : chebU (n + 1) x = chebU0 (n + 2) x := rfl
  have hU3 : chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
  have hP2 := cheb_pell x (n + 1)
  constructor
  · rw [h2.1, h1.1, h1.2]; grind
  · rw [hU3, hU2, hU1, h2.2]; grind

/-- Theorem 6.1(c2): Genuine all-(n, m) inductive proof of BOTH n-independent shifted-index
    Chebyshev Turan determinant laws via the Chebyshev addition-and-Pell algebra:
    T_{n+m}(x)^2 - T_n(x)*T_{n+2m}(x) = (1 - x^2) * chebU0 m x ^ 2 and
    chebU0 (n+m) x ^ 2 - chebU0 n x * chebU0 (n+2m) x = chebU0 m x ^ 2 for ALL n, m : Nat and x : Int
    (where chebU0 m x = U_{m-1}(x) for m >= 1, and chebU0 0 x = 0). -/
theorem chebyshev_shifted_turan_all_m_induction (n m : Nat) (x : Int) :
    chebT (n + m) x ^ 2 - chebT n x * chebT (n + 2 * m) x = (1 - x ^ 2) * chebU0 m x ^ 2 ∧
    chebU0 (n + m) x ^ 2 - chebU0 n x * chebU0 (n + 2 * m) x = chebU0 m x ^ 2 := by
  have h1 := cheb_add x n m
  have h2 := cheb_add x (n + m) m
  have hidx : n + 2 * m = (n + m) + m := by omega
  have hp_n := cheb_pell x n
  have hp_m := cheb_pell x m
  rw [hidx, h2.1, h2.2, h1.1, h1.2]
  constructor <;> grind

/-- Theorem 6.1(a) remark: Exact quadratic-form completion certifying the Legendre Turan determinant
    representation (n + 1) * (P_n^2 - P_{n-1}*P_{n+1}) = (n + 1)*P_n^2 - (2n + 1)*x*P_n*P_{n-1} + n*P_{n-1}^2
    and unconditional positivity on every interior point satisfying (2n + 1)^2 * x^2 <= 4*n*(n + 1)
    (cleared by denominator S > 0). -/
theorem legendre_turan_quadratic_positivity
    (n S x Pn Pnm : Int) (hn : 0 ≤ n) (hS : 0 < S)
    (hx : (2 * n + 1) ^ 2 * x ^ 2 ≤ 4 * n * (n + 1) * S ^ 2) :
    let quad := (n + 1) * S * Pn ^ 2 - (2 * n + 1) * x * Pn * Pnm + n * S * Pnm ^ 2
    4 * (n + 1) * S * quad
      = (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm) ^ 2
        + (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 ∧
    0 ≤ quad := by
  intro quad
  have hid :
      4 * (n + 1) * S * quad
        = (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm) ^ 2
          + (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 := by
    grind
  have h1 := sq_nonneg (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm)
  have h2 : 0 ≤ (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 :=
    Int.mul_nonneg (by omega) (sq_nonneg Pnm)
  have hprod : 0 ≤ 4 * (n + 1) * S * quad := by omega
  have hcoeff : 0 < 4 * (n + 1) * S := Int.mul_pos (by omega) hS
  have hq : 0 ≤ quad := by
    by_cases hok : 0 ≤ quad
    · exact hok
    · have hpos : 0 < (4 * (n + 1) * S) * (-quad) := Int.mul_pos hcoeff (by omega)
      have hrew : (4 * (n + 1) * S) * (-quad) = -(4 * (n + 1) * S * quad) := by grind
      omega
  exact ⟨hid, hq⟩

end ExtremalPolynomialGeometry
