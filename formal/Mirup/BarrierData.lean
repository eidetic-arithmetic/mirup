import Mirup.Slots
import Mirup.TypeLP

/-!
# Data of the barrier instance, with kernel-checked facts

Thirteen types `0, …, 12` (named `1–9, A–D` in the paper) with integer sizes on capacity `8820`.
The finite facts are checked by kernel `decide`; `Mirup.BarrierInstance` (file
`BarrierInstance.lean`) derives its LP value, optimum and rounding failure from them.
-/

open Finset

namespace Mirup.BarrierInstance

def sizeList : List ℕ := [4410, 3780, 2940, 2205, 1764, 1470, 1260, 1140, 1050, 980, 420, 252, 180]
def w (t : Fin 13) : ℕ := sizeList.getD t 0

def typeList : List (Fin 13) :=
  [0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7,
   7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12]

def τ (i : Fin 69) : Fin 13 := typeList[i.1]'(by have : typeList.length = 69 := rfl; omega)

noncomputable def σ (t : Fin 13) : ℝ := (w t : ℝ) / 8820
noncomputable def s : Sizes 69 := σ ∘ τ

/-- The thirteen supported columns. -/
def colTable : List (List ℕ) :=
  [[0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0],
   [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7],
   [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 2, 0, 0], [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def col (j t : Fin 13) : ℕ := (colTable.getD j []).getD t 0

/-- The basic solution, scaled by `17640`. -/
def xList : List ℕ :=
  [17271, 10584, 14700, 14112, 12096, 15680, 15435, 12600, 8820, 14700, 15120, 12006, 13230]
def X (j : Fin 13) : ℕ := xList.getD j 0

lemma col_full : ∀ j : Fin 13, ∑ t, col j t * w t = 8820 := by decide
lemma X_sum : ∑ j, X j = 176354 := by decide
lemma demand : ∀ t : Fin 13, #(univ.filter fun i => τ i = t) * 17640 = ∑ j, X j * col j t := by
  decide
lemma X_range : ∀ j : Fin 13, 0 < X j ∧ X j < 17640 := by decide

/-- `17640` times the inverse of the matrix of columns. -/
def invTable : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 8820, 0, 0, 0, 0], [-3780, 0, 0, 0, 8820, 0, 0, 0, 0, 0, 0, 2520, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5880, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4410],
   [0, 0, 0, 3528, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2940, 0, 0, 0],
   [-1260, 0, 2940, 0, 0, 0, 0, 0, 0, 0, 0, 840, 0],
   [-720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2520, 480, 0],
   [-315, 0, 0, 0, 0, 0, 2205, 0, 0, 0, 0, 210, 0], [0, 0, 0, 0, 0, 1960, 0, 0, 0, 0, 0, 0, 0],
   [2520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1680, 0],
   [1512, 3528, 0, 0, -3528, 0, 0, 0, 0, 0, 0, -1008, 0],
   [1080, 0, 0, 0, -2520, 0, 0, 2520, 0, 0, 0, -720, 0]]

def inv (t i : Fin 13) : ℤ := (invTable.getD t []).getD i 0

lemma col_inv : ∀ j i : Fin 13, ∑ t, (col j t : ℤ) * inv t i = if j = i then 17640 else 0 := by
  decide +kernel

lemma volume_nat : ∑ i, w (τ i) = 88177 := by decide

def binList : List (Fin 10) :=
  [9, 8, 8, 7, 6, 9, 5, 5, 4, 3, 3, 2, 5, 2, 1, 1, 4, 4, 4, 4, 2, 7, 6, 3, 0, 0, 1, 0, 0, 0, 0,
   0, 9, 3, 3, 3, 1, 1, 1, 7, 7, 7, 6, 6, 6, 2, 1, 9, 8, 8, 8, 7, 7, 6, 6, 5, 2, 2, 2, 2, 0, 5,
   5, 5, 2, 2, 2, 2, 0]

def bin (i : Fin 69) : Fin 10 := binList[i.1]'(by have : binList.length = 69 := rfl; omega)

lemma bins_fit : ∀ b : Fin 10, ∑ i ∈ univ.filter (fun i => bin i = b), w (τ i) ≤ 8820 := by
  decide

/-- Prefix slot count of column `j` up to type `i`. -/
def P (j i : Fin 13) : ℕ := ∑ t ∈ univ.filter (· ≤ i), col j t
/-- Prefix demand up to type `i`. -/
def D (i : Fin 13) : ℕ := #(univ.filter fun x => τ x ≤ i)

/-- All lists of length `r` with sum `k`. -/
def comps : ℕ → ℕ → List (List ℕ)
  | k, 0 => if k = 0 then [[]] else []
  | k, r + 1 => (List.range (k + 1)).flatMap fun a => (comps (k - a) r).map (a :: ·)

/-- `P` as a table. -/
def Ptab : List (List ℕ) :=
  [[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 9, 9, 9],
   [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7],
   [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 9, 9, 9],
   [0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9],
   [0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 9, 9, 9],
   [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 9],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 6],
   [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 9, 9, 9],
   [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]]
/-- `D` as a table. -/
def Dtab : List ℕ := [1, 5, 9, 12, 16, 21, 26, 32, 39, 47, 61, 64, 69]

lemma P_eq : ∀ j i : Fin 13, P j i = (Ptab.getD j []).getD i 0 := by decide
lemma D_eq : ∀ i : Fin 13, D i = Dtab.getD i 0 := by decide

/-- Some prefix inequality fails for the multiplicities `v`. -/
def violates (v : List ℕ) : Bool :=
  (List.range 13).any fun i =>
    ((List.range 13).map fun j => v.getD j 0 * (Ptab.getD j []).getD i 0).sum < Dtab.getD i 0

/-- Columns `1,1,1,2,2,3,3,3,3,4,9,10` of the paper (zero-based here). -/
def twelve : Fin 12 → Fin 13 := ![0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 8, 9]

lemma twelve_prefix : Slots.Prefix τ (fun c => col (twelve c)) := by
  unfold Slots.Prefix; decide

end Mirup.BarrierInstance
