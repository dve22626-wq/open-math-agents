import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

-- Shorter proof of Arxiv.1609.08688.maximalLength_four (first proved by @Genbox, #396).
-- Exhaustive kernel search: no 2-increasing chain of 9 triples in [1,4]^3; an explicit chain of 8.
open Arxiv.«1609.08688»

def l (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 && a.2.1 < b.2.1 || a.1 < b.1 && a.2.2 < b.2.2 || a.2.1 < b.2.1 && a.2.2 < b.2.2

def n : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _ => false
  | k + 1, c => c.all fun b => n k (c.filter (l b))

def L := [1, 2, 3, 4]

def T := L ×ˢ L ×ˢ L

def f (a : Fin 3 → ℕ) := (a 0, a 1, a 2)

theorem S : ∀ (s : List _) k c, n k c → s.Pairwise (l · ·) → (∀ a ∈ s, a ∈ c) → s.length < k
  | _, 0, _, h, _, _ => by simp [n] at h
  | [], _ + 1, _, _, _, _ => by simp
  | a :: t, k + 1, c, h, p, m => by
    simp only [n, List.all_eq_true, List.pairwise_cons] at h p
    have := S t k _ (h a (m a (by simp))) p.2 fun x y => List.mem_filter.2 ⟨m x (by simp [y]), p.1 x y⟩
    simp; omega

theorem K : n 9 T := by decide +kernel

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four := by
  refine IsGreatest.csSup_eq ⟨⟨[![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![2, 2, 4], ![3, 3, 1], ![3, 4, 2],
    ![4, 3, 3], ![4, 4, 4]], by simp [Set.range_subset_iff, Fin.forall_fin_succ], by
      unfold IsIncreasing₂ lt₂; decide, rfl⟩, ?_⟩
  rintro _ ⟨s, r, h, rfl⟩
  have := S (s.map f) 9 T K (List.pairwise_map.2 <| h.imp fun {a b} ⟨i, j, h, x, y⟩ => by
    fin_cases i <;> fin_cases j <;> simp_all [l, f]) (List.forall_mem_map.2 fun a m => by
    have h (i : Fin 3) : a i ∈ L := by have := r a m ⟨i, rfl⟩; simp [L] at *; omega
    simp [T, f, List.mem_product, h])
  simp at this; omega
