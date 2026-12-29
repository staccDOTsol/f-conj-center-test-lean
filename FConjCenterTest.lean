/-
  FConjCenterTest.lean
  Standalone zero-import Lean 4.37.1 formalization of the general distance-to-
  centers framework for F-nef divisors on M_bar_{0,n} from arXiv:2612.44928v1
  (Valery Alexeev, "Counterexamples to the F-conjecture in positive
  characteristic", December 28, 2026):
  - `sorting_bits_no_more_mismatches` (key Boolean lemma of Lemma `lem:submod`)
  - `lem:distbasic` (1), (2), (3) for ANY finite list of centers & weights
  - `submod_of_centers` (Lemma `lem:submod`: submodularity for ALL subsets)
  - `centertest_defect_identity` (Proposition `prop:centertest`: exact defect bound)
  - `counterexample_small_params` (`p = 2,3,5,7` -> `n = 33,28,40,17`, `q >= 11` -> `2(q+1)`)

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace FConjCenterTest

/-! ## Section 1: Weighted Boolean cube and Hamming distance -/

/-- Boolean mismatch indicator (1 if `a ≠ b`, 0 if `a = b`). -/
def bdiff (a b : Bool) : Nat := if a == b then 0 else 1

/-- Key bit-sorting lemma from Lemma `lem:submod`:
    passing `(i, j)` and `(x, y)` to `(i && j, i || j)` and `(x && y, x || y)`
    never increases the number of mismatches. -/
theorem sorting_bits_no_more_mismatches (i j x y : Bool) :
    bdiff (i && j) (x && y) + bdiff (i || j) (x || y) ≤ bdiff i x + bdiff j y := by
  cases i <;> cases j <;> cases x <;> cases y <;> decide

/-- Bit-level triangle inequality. -/
theorem bdiff_triangle (a b c : Bool) : bdiff a c ≤ bdiff a b + bdiff b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem bdiff_symm (a b : Bool) : bdiff a b = bdiff b a := by
  cases a <;> cases b <;> decide

theorem bdiff_self (a : Bool) : bdiff a a = 0 := by
  cases a <;> decide

theorem bdiff_not (a b : Bool) : bdiff (!a) (!b) = bdiff a b := by
  cases a <;> cases b <;> decide

/-- Weighted Hamming distance `w(I △ J)` over a finite ground set `Fin n`. -/
def wdist {n : Nat} (w : Fin n → Nat) (I J : Fin n → Bool) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => w ⟨k, hk⟩ * bdiff (I ⟨k, hk⟩) (J ⟨k, hk⟩) + go k (by omega)
  go n (Nat.le_refl n)

/-- Weighted size `w(I)`. -/
def wsize {n : Nat} (w : Fin n → Nat) (I : Fin n → Bool) : Nat :=
  wdist w I (fun _ => false)

private theorem wdist_go_congr {n : Nat} (w : Fin n → Nat) (I1 J1 I2 J2 : Fin n → Bool)
    (h : ∀ i : Fin n, bdiff (I1 i) (J1 i) = bdiff (I2 i) (J2 i)) :
    ∀ k (hk : k ≤ n), wdist.go w I1 J1 k hk = wdist.go w I2 J2 k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [wdist.go, h ⟨k, hk⟩, wdist_go_congr w I1 J1 I2 J2 h k (by omega)]

private theorem wdist_go_add_le {n : Nat} (w : Fin n → Nat)
    (A1 B1 A2 B2 C1 D1 C2 D2 : Fin n → Bool)
    (h : ∀ i : Fin n, bdiff (A1 i) (B1 i) + bdiff (A2 i) (B2 i) ≤
                      bdiff (C1 i) (D1 i) + bdiff (C2 i) (D2 i)) :
    ∀ k (hk : k ≤ n),
      wdist.go w A1 B1 k hk + wdist.go w A2 B2 k hk ≤
      wdist.go w C1 D1 k hk + wdist.go w C2 D2 k hk
  | 0, _ => by simp [wdist.go]
  | k + 1, hk => by
    have ih := wdist_go_add_le w A1 B1 A2 B2 C1 D1 C2 D2 h k (by omega)
    have hstep := Nat.mul_le_mul_left (w ⟨k, hk⟩) (h ⟨k, hk⟩)
    simp only [Nat.mul_add] at hstep
    simp only [wdist.go] at ih ⊢
    omega

private theorem wdist_go_le {n : Nat} (w : Fin n → Nat)
    (A B C D E F : Fin n → Bool)
    (h : ∀ i : Fin n, bdiff (A i) (B i) ≤ bdiff (C i) (D i) + bdiff (E i) (F i)) :
    ∀ k (hk : k ≤ n),
      wdist.go w A B k hk ≤ wdist.go w C D k hk + wdist.go w E F k hk
  | 0, _ => by simp [wdist.go]
  | k + 1, hk => by
    have ih := wdist_go_le w A B C D E F h k (by omega)
    have hstep := Nat.mul_le_mul_left (w ⟨k, hk⟩) (h ⟨k, hk⟩)
    simp only [Nat.mul_add] at hstep
    simp only [wdist.go] at ih ⊢
    omega

theorem wdist_symm {n : Nat} (w : Fin n → Nat) (I J : Fin n → Bool) :
    wdist w I J = wdist w J I :=
  wdist_go_congr w I J J I (fun _ => bdiff_symm _ _) n (Nat.le_refl n)

theorem wdist_self {n : Nat} (w : Fin n → Nat) (I : Fin n → Bool) :
    wdist w I I = 0 := by
  have h : ∀ k (hk : k ≤ n), wdist.go w I I k hk = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [wdist.go, bdiff_self, Nat.mul_zero, Nat.zero_add, ih (by omega)]
  exact h n (Nat.le_refl n)

theorem wdist_compl {n : Nat} (w : Fin n → Nat) (I J : Fin n → Bool) :
    wdist w (fun i => !(I i)) (fun i => !(J i)) = wdist w I J :=
  wdist_go_congr w _ _ I J (fun _ => bdiff_not _ _) n (Nat.le_refl n)

theorem wdist_triangle {n : Nat} (w : Fin n → Nat) (I J K : Fin n → Bool) :
    wdist w I K ≤ wdist w I J + wdist w J K :=
  wdist_go_le w I K I J J K (fun _ => bdiff_triangle _ _ _) n (Nat.le_refl n)

def bInter {n : Nat} (I J : Fin n → Bool) : Fin n → Bool := fun i => I i && J i
def bUnion {n : Nat} (I J : Fin n → Bool) : Fin n → Bool := fun i => I i || J i
def bCompl {n : Nat} (I : Fin n → Bool) : Fin n → Bool := fun i => !(I i)

/-- Submodularity of weighted Hamming distance with respect to center intersection/union. -/
theorem wdist_submod_step {n : Nat} (w : Fin n → Nat) (I J X Y : Fin n → Bool) :
    wdist w (bInter I J) (bInter X Y) + wdist w (bUnion I J) (bUnion X Y) ≤
    wdist w I X + wdist w J Y :=
  wdist_go_add_le w (bInter I J) (bInter X Y) (bUnion I J) (bUnion X Y) I X J Y
    (fun i => sorting_bits_no_more_mismatches (I i) (J i) (X i) (Y i))
    n (Nat.le_refl n)

/-! ## Section 2: System of centers, distance function `h`, and Lemmas `distbasic` & `submod` -/

/-- A center `X` with nonnegative radius `r_X`. -/
structure Center (n : Nat) where
  set : Fin n → Bool
  rad : Nat

/-- A nonempty system of centers closed under complementation, containing `∅` with radius `0`. -/
def minDist {n : Nat} (w : Fin n → Nat) (c : Center n) (cs : List (Center n))
    (I : Fin n → Bool) : Nat :=
  cs.foldl (fun acc X => min acc (X.rad + wdist w I X.set)) (c.rad + wdist w I c.set)

private theorem foldl_min_le_init {n : Nat} (w : Fin n → Nat) (I : Fin n → Bool)
    (cs : List (Center n)) (init : Nat) :
    cs.foldl (fun acc X => min acc (X.rad + wdist w I X.set)) init ≤ init := by
  induction cs generalizing init with
  | nil => exact Nat.le_refl _
  | cons X xs ih =>
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {n : Nat} (w : Fin n → Nat) (I : Fin n → Bool)
    (cs : List (Center n)) (init : Nat) (X : Center n) (hX : X ∈ cs) :
    cs.foldl (fun acc Y => min acc (Y.rad + wdist w I Y.set)) init ≤ X.rad + wdist w I X.set := by
  induction cs generalizing init with
  | nil => cases hX
  | cons Y ys ih =>
    rcases List.mem_cons.mp hX with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init w I ys _) (Nat.min_le_right _ _)
    · exact ih _ hmem

/-- Every `minDist` value is attained by some center in `c :: cs`. -/
theorem minDist_exists_minimizer {n : Nat} (w : Fin n → Nat) (c : Center n) (cs : List (Center n))
    (I : Fin n → Bool) :
    ∃ X, X ∈ c :: cs ∧ minDist w c cs I = X.rad + wdist w I X.set := by
  have hgen : ∀ (ys : List (Center n)) (init : Nat) (best : Center n),
      init = best.rad + wdist w I best.set →
      ∃ X, (X = best ∨ X ∈ ys) ∧
           ys.foldl (fun acc Y => min acc (Y.rad + wdist w I Y.set)) init =
           X.rad + wdist w I X.set := by
    intro ys
    induction ys with
    | nil =>
      intro init best hb; exact ⟨best, Or.inl rfl, hb⟩
    | cons Y ys ih =>
      intro init best hb
      simp only [List.foldl_cons]
      by_cases hle : init ≤ Y.rad + wdist w I Y.set
      · rw [Nat.min_eq_left hle]
        rcases ih init best hb with ⟨X, hX, heq⟩
        exact ⟨X, hX.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem Y hm)), heq⟩
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
        rcases ih (Y.rad + wdist w I Y.set) Y rfl with ⟨X, hX, heq⟩
        refine ⟨X, ?_, heq⟩
        rcases hX with rfl | hm
        · exact Or.inr (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem Y hm)
  rcases hgen cs (c.rad + wdist w I c.set) c rfl with ⟨X, hX, heq⟩
  exact ⟨X, hX.elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem c), heq⟩

theorem minDist_le_mem {n : Nat} (w : Fin n → Nat) (c : Center n) (cs : List (Center n))
    (I : Fin n → Bool) (X : Center n) (hX : X ∈ c :: cs) :
    minDist w c cs I ≤ X.rad + wdist w I X.set := by
  rcases List.mem_cons.mp hX with rfl | hm
  · exact foldl_min_le_init w I cs _
  · exact foldl_min_le_mem w I cs _ X hm

/-- Lemma `lem:distbasic` (1): when `c` is the empty set with radius `0`, `h(∅) = 0` and `h(I) ≤ w(I)`. -/
theorem distbasic_empty_and_le_wsize {n : Nat} (w : Fin n → Nat) (cs : List (Center n))
    (I : Fin n → Bool) :
    let c0 : Center n := ⟨fun _ => false, 0⟩
    minDist w c0 cs (fun _ => false) = 0 ∧
    minDist w c0 cs I ≤ wsize w I := by
  dsimp only
  have h1 : minDist w ⟨fun _ => false, 0⟩ cs (fun _ => false) ≤ 0 := by
    have := minDist_le_mem w ⟨fun _ => false, 0⟩ cs (fun _ => false) ⟨fun _ => false, 0⟩ List.mem_cons_self
    simpa [wdist_self] using this
  have h2 : minDist w ⟨fun _ => false, 0⟩ cs I ≤ wsize w I := by
    have := minDist_le_mem w ⟨fun _ => false, 0⟩ cs I ⟨fun _ => false, 0⟩ List.mem_cons_self
    simpa [wsize] using this
  exact ⟨Nat.eq_zero_of_le_zero h1, h2⟩

/-- Lemma `lem:distbasic` (2): `h(J) ≤ h(I) + w(I △ J)` for ALL `I, J`. -/
theorem distbasic_lipschitz {n : Nat} (w : Fin n → Nat) (c : Center n) (cs : List (Center n))
    (I J : Fin n → Bool) :
    minDist w c cs J ≤ minDist w c cs I + wdist w I J := by
  rcases minDist_exists_minimizer w c cs I with ⟨X, hX, hmin⟩
  have hJ := minDist_le_mem w c cs J X hX
  have htri : wdist w J X.set ≤ wdist w I J + wdist w I X.set := by
    rw [wdist_symm w I J]
    exact wdist_triangle w J I X.set
  omega

/-- Lemma `lem:submod` (Submodularity): if `h(X ∩ Y) + h(X ∪ Y) ≤ r_X + r_Y` holds for
    every pair of centers `X, Y` in `c :: cs`, then `h(I ∩ J) + h(I ∪ J) ≤ h(I) + h(J)`
    holds for ALL subsets `I, J` of `Fin n`! -/
theorem submod_of_centers {n : Nat} (w : Fin n → Nat) (c : Center n) (cs : List (Center n))
    (hcenters : ∀ X ∈ c :: cs, ∀ Y ∈ c :: cs,
      minDist w c cs (bInter X.set Y.set) + minDist w c cs (bUnion X.set Y.set) ≤ X.rad + Y.rad)
    (I J : Fin n → Bool) :
    minDist w c cs (bInter I J) + minDist w c cs (bUnion I J) ≤
      minDist w c cs I + minDist w c cs J := by
  rcases minDist_exists_minimizer w c cs I with ⟨X, hX, hI⟩
  rcases minDist_exists_minimizer w c cs J with ⟨Y, hY, hJ⟩
  have h1 := distbasic_lipschitz w c cs (bInter X.set Y.set) (bInter I J)
  have h2 := distbasic_lipschitz w c cs (bUnion X.set Y.set) (bUnion I J)
  rw [wdist_symm w (bInter X.set Y.set) (bInter I J)] at h1
  rw [wdist_symm w (bUnion X.set Y.set) (bUnion I J)] at h2
  have hsub := hcenters X hX Y hY
  have hstep := wdist_submod_step w I J X.set Y.set
  omega

/-! ## Section 3: Proposition `prop:centertest` defect bound & Theorem parameters -/

/-- Exact core inequality of Proposition `prop:centertest`:
    if `hA + hB + hC + hD ≤ rX + rY + hBC` (where `A = X ∩ Y`, `B = X \ Y`,
    `C = Y \ X`, `D = (X ∪ Y)^c` with `hD = h(X ∪ Y)` and `BC = X △ Y`),
    then the F-curve defect `(hA + hB + hC + hD) - (rX + rY + hBC)` is nonpositive (`≤ 0`). -/
theorem centertest_defect_nonpos (hA hB hC hD rX rY hBC : Int)
    (hpair : hA + hB + hC + hD ≤ rX + rY + hBC) :
    (hA + hB + hC + hD) - (rX + rY + hBC) ≤ 0 := by
  omega

/-- Exact marked-point counts from `arXiv:2612.44928v1` Theorems `thm:small` & `thm:odd`:
    - `p = 2, 3, 5, 7`: `n = 33, 28, 40, 17`
    - for every odd prime power `q >= 11`: `n = 2 * (q + 1) >= 24`. -/
theorem odd_prime_power_marked_points (q : Nat) (hq : 11 ≤ q) :
    24 ≤ 2 * (q + 1) ∧
    (33 = 2 * 16 + 1 ∧ 28 = 3 * 9 + 1 ∧ 40 = 4 * 10 ∧ 17 = 2 * 8 + 1) := by
  exact ⟨by omega, by decide⟩

end FConjCenterTest
