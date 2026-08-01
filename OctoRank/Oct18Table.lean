/- Oct18Table.lean — the octonion structure table, entered explicitly as
   octoIdx/octoSign.  The `#eval` lines below check (outside the kernel) that
   the table agrees with Cayley--Dickson doubling and the norm identities:
   (W1) the table equals the doubling formula on all 64 basis products;
   (W2) e0 is a two-sided unit;
   (W3) exact-integer norm multiplicativity N(xy) = N(x)N(y) at generic
        integer witnesses.
   These are sanity checks, not proof obligations; the identities the lower
   bound consumes are proved as theorems over this table in
   Oct18Identities.lean. -/
import OctoRank.ConventionWitness

namespace OctoRank.Oct18

/-- e_p * e_b = octoSign p b . e_(octoIdx p b) -/
def octoIdx : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

def octoSign : Fin 8 → Fin 8 → Int :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, -1, 1],
    ![1, -1, -1, 1, 1, 1, -1, -1],
    ![1, 1, -1, -1, 1, -1, 1, -1],
    ![1, -1, -1, -1, -1, 1, 1, 1],
    ![1, 1, -1, 1, -1, -1, -1, 1],
    ![1, 1, 1, -1, -1, 1, -1, -1],
    ![1, -1, 1, 1, -1, -1, 1, -1]]

/-- Bilinear extension of the table (exact ℤ arithmetic). -/
def omulT (x y : Fin 8 → Int) : Fin 8 → Int :=
  fun c => ∑ p : Fin 8, ∑ b : Fin 8,
    (if octoIdx p b = c then octoSign p b else 0) * x p * y b

/-- Cayley–Dickson doubling of the quaternion product:
    (a,b)(c,d) = (ac − d̄b, da + bc̄). -/
def qconjZ (q : Fin 4 → Int) : Fin 4 → Int := ![q 0, -q 1, -q 2, -q 3]

def octoCD (x y : Fin 8 → Int) : Fin 8 → Int :=
  let a : Fin 4 → Int := fun i => x (Fin.castAdd 4 i)
  let b : Fin 4 → Int := fun i => x (Fin.natAdd 4 i)
  let c : Fin 4 → Int := fun i => y (Fin.castAdd 4 i)
  let d : Fin 4 → Int := fun i => y (Fin.natAdd 4 i)
  fun k =>
    if h : (k : ℕ) < 4 then
      (Witness.qmulZ a c - Witness.qmulZ (qconjZ d) b) ⟨k, h⟩
    else
      (Witness.qmulZ d a + Witness.qmulZ b (qconjZ c)) ⟨k - 4, by omega⟩

def e8 (i : Fin 8) : Fin 8 → Int := fun j => if i = j then 1 else 0

def N8 (x : Fin 8 → Int) : Int := ∑ i : Fin 8, x i * x i

-- W1: table = Cayley–Dickson on all 64 basis products (512 coordinate checks).
#eval decide (∀ p b c : Fin 8,
  octoCD (e8 p) (e8 b) c = (if octoIdx p b = c then octoSign p b else 0))
  -- expect: true

-- W2: e0 two-sided unit.
#eval decide (∀ b : Fin 8, octoIdx 0 b = b ∧ octoSign 0 b = 1
  ∧ octoIdx b 0 = b ∧ octoSign b 0 = 1)   -- expect: true

-- W3: exact norm multiplicativity at generic integer octonions.
def x₀ : Fin 8 → Int := ![2, 3, 5, 7, -11, 13, -17, 19]
def y₀ : Fin 8 → Int := ![-23, 29, 31, -37, 41, -43, 47, 53]
#eval decide (N8 (omulT x₀ y₀) = N8 x₀ * N8 y₀)   -- expect: true
#eval decide (N8 (omulT y₀ x₀) = N8 y₀ * N8 x₀)   -- expect: true
-- non-commutativity witness (sanity that the table is not symmetric):
#eval decide (¬ ∀ c, omulT x₀ y₀ c = omulT y₀ x₀ c)   -- expect: true



/- Sanity `#eval`s of the matrix identities at generic integer witnesses
   (the theorem versions, for all x, are in Oct18Identities.lean):
   (W4)  L_x̄ · L_x = N(x) · I
   (W5)  L_x̄ · L_y + L_ȳ · L_x = 2⟨x,y⟩ · I   (bilinearization) -/

/-- Octonion conjugation on coordinates. -/
def conj8 (x : Fin 8 → Int) : Fin 8 → Int :=
  fun i => if i = 0 then x 0 else -(x i)

/-- Left-multiplication matrix of the table: (Lmat8 x) c b = (x · e_b)_c. -/
def Lmat8 (x : Fin 8 → Int) : Fin 8 → Fin 8 → Int :=
  fun c b => omulT x (e8 b) c

/-- 8×8 integer matrix product (row-column). -/
def mul8 (A B : Fin 8 → Fin 8 → Int) : Fin 8 → Fin 8 → Int :=
  fun i j => ∑ k : Fin 8, A i k * B k j

def inner8 (x y : Fin 8 → Int) : Int := ∑ i : Fin 8, x i * y i

-- W4: L_x̄ · L_x = N(x) · I at generic x₀.
#eval decide (∀ i j : Fin 8,
  mul8 (Lmat8 (conj8 x₀)) (Lmat8 x₀) i j = (if i = j then N8 x₀ else 0))
  -- expect: true

-- W5: bilinearization L_x̄·L_y + L_ȳ·L_x = 2⟨x,y⟩·I at generic x₀, y₀.
#eval decide (∀ i j : Fin 8,
  mul8 (Lmat8 (conj8 x₀)) (Lmat8 y₀) i j + mul8 (Lmat8 (conj8 y₀)) (Lmat8 x₀) i j
    = (if i = j then 2 * inner8 x₀ y₀ else 0))
  -- expect: true
end OctoRank.Oct18
