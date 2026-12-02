import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6842_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [7, 11, 13, 14, 17, 20, 24, 31, 34, 41, 44, 47, 48, 54, 58]

def tbl : List (Nat × Nat × Nat) := [(7, 11, 3), (7, 13, 5), (7, 14, 6), (7, 17, 1), (7, 20, 5), (7, 24, 0), (7, 31, 15), (7, 34, 2), (7, 41, 1), (7, 44, 5), (7, 47, 15), (7, 48, 0), (7, 54, 6), (7, 58, 2), (11, 7, 3), (11, 13, 15), (11, 14, 15), (11, 17, 1), (11, 20, 0), (11, 24, 8), (11, 31, 15), (11, 34, 2), (11, 41, 43), (11, 44, 8), (11, 47, 15), (11, 48, 0), (11, 54, 2), (11, 58, 27), (13, 7, 5), (13, 11, 15), (13, 14, 15), (13, 17, 1), (13, 20, 5), (13, 24, 8), (13, 31, 15), (13, 34, 0), (13, 41, 45), (13, 44, 45), (13, 47, 15), (13, 48, 0), (13, 54, 5), (13, 58, 8), (14, 7, 6), (14, 11, 15), (14, 13, 15), (14, 17, 0), (14, 20, 6), (14, 24, 8), (14, 31, 15), (14, 34, 2), (14, 41, 8), (14, 44, 46), (14, 47, 15), (14, 48, 0), (14, 54, 6), (14, 58, 30), (17, 7, 1), (17, 11, 1), (17, 13, 1), (17, 14, 0), (17, 20, 16), (17, 24, 16), (17, 31, 21), (17, 34, 0), (17, 41, 1), (17, 44, 0), (17, 47, 1), (17, 48, 16), (17, 54, 16), (17, 58, 16), (20, 7, 5), (20, 11, 0), (20, 13, 5), (20, 14, 6), (20, 17, 16), (20, 24, 16), (20, 31, 21), (20, 34, 0), (20, 41, 0), (20, 44, 28), (20, 47, 5), (20, 48, 16), (20, 54, 22), (20, 58, 16), (24, 7, 0), (24, 11, 8), (24, 13, 8), (24, 14, 8), (24, 17, 16), (24, 20, 16), (24, 31, 25), (24, 34, 0), (24, 41, 8), (24, 44, 8), (24, 47, 8), (24, 48, 16), (24, 54, 16), (24, 58, 56), (31, 7, 15), (31, 11, 15), (31, 13, 15), (31, 14, 15), (31, 17, 21), (31, 20, 21), (31, 24, 25), (31, 34, 2), (31, 41, 15), (31, 44, 15), (31, 47, 15), (31, 48, 16), (31, 54, 22), (31, 58, 27), (34, 7, 2), (34, 11, 2), (34, 13, 0), (34, 14, 2), (34, 17, 0), (34, 20, 0), (34, 24, 0), (34, 31, 2), (34, 41, 40), (34, 44, 40), (34, 47, 42), (34, 48, 50), (34, 54, 50), (34, 58, 42), (41, 7, 1), (41, 11, 43), (41, 13, 45), (41, 14, 8), (41, 17, 1), (41, 20, 0), (41, 24, 8), (41, 31, 15), (41, 34, 40), (41, 44, 40), (41, 47, 43), (41, 48, 40), (41, 54, 37), (41, 58, 40), (44, 7, 5), (44, 11, 8), (44, 13, 45), (44, 14, 46), (44, 17, 0), (44, 20, 28), (44, 24, 8), (44, 31, 15), (44, 34, 40), (44, 41, 40), (44, 47, 45), (44, 48, 40), (44, 54, 46), (44, 58, 40), (47, 7, 15), (47, 11, 15), (47, 13, 15), (47, 14, 15), (47, 17, 1), (47, 20, 5), (47, 24, 8), (47, 31, 15), (47, 34, 42), (47, 41, 43), (47, 44, 45), (47, 48, 37), (47, 54, 46), (47, 58, 42), (48, 7, 0), (48, 11, 0), (48, 13, 0), (48, 14, 0), (48, 17, 16), (48, 20, 16), (48, 24, 16), (48, 31, 16), (48, 34, 50), (48, 41, 40), (48, 44, 40), (48, 47, 37), (48, 54, 50), (48, 58, 50), (54, 7, 6), (54, 11, 2), (54, 13, 5), (54, 14, 6), (54, 17, 16), (54, 20, 22), (54, 24, 16), (54, 31, 22), (54, 34, 50), (54, 41, 37), (54, 44, 46), (54, 47, 46), (54, 48, 50), (54, 58, 50), (58, 7, 2), (58, 11, 27), (58, 13, 8), (58, 14, 30), (58, 17, 16), (58, 20, 16), (58, 24, 56), (58, 31, 27), (58, 34, 42), (58, 41, 40), (58, 44, 40), (58, 47, 42), (58, 48, 50), (58, 54, 50)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((2778365584 : Nat) + (2227278559 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((2778365584 : Nat) + (2227278559 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
    ∀ i : Fin 6, pt (w p q) i = pt p i ∨ pt (w p q) i = pt q i := by
  decide +kernel

theorem pts_card : pts.toFinset.card = 15 := by decide +kernel

theorem span (c : Fin 6 → Fin 3) (x y z : Fin 6 → Bool) (hz : ∀ i, z i = x i ∨ z i = y i)
    (hx : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0))
    (hy : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if y i then 1 else 0)) :
    ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases hz i with h | h <;> rw [h]
  · exact hx i
  · exact hy i

end PEqualNP.Outside.L_lib_6842_aux

open PEqualNP.Outside.L_lib_6842_aux in
theorem PEqualNP.Outside.L_lib_6842 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2778365584 : Nat) + (2227278559 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  dsimp only
  rintro ⟨cover, hcard, h⟩
  have hc : ∀ p : Nat, ∃ c : Fin 6 → Fin 3, p ∈ pts →
      c ∈ cover ∧ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if pt p i then 1 else 0) := by
    intro p
    by_cases hp : p ∈ pts
    · obtain ⟨c, hc1, hc2⟩ := (h (pt p)).mp (pts_on p hp)
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨fun _ => 2, fun h' => absurd h' hp⟩
  choose g hg using hc
  have hle : pts.toFinset.card ≤ cover.card := by
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      exact (hg p (List.mem_toFinset.mp hp)).1
    · intro p hp q hq hpq
      by_contra hne
      have hp' := List.mem_toFinset.mp hp
      have hq' := List.mem_toFinset.mp hq
      obtain ⟨hoff, hz⟩ := pts_sep p hp' q hq' hne
      have hcov := span (g p) (pt p) (pt q) (pt (w p q)) hz (hg p hp').2 (by rw [hpq]; exact (hg q hq').2)
      have hon := (h (pt (w p q))).mpr ⟨g p, (hg p hp').1, hcov⟩
      rw [hoff] at hon
      exact Bool.false_ne_true hon
  rw [pts_card] at hle
  omega
