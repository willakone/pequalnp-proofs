import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6670_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 3, 9, 10, 17, 18, 24, 27, 29, 30, 33, 34, 36, 48, 63]

def tbl : List (Nat × Nat × Nat) := [(0, 3, 1), (0, 9, 1), (0, 10, 2), (0, 17, 1), (0, 18, 2), (0, 24, 16), (0, 27, 1), (0, 29, 1), (0, 30, 2), (0, 33, 1), (0, 34, 2), (0, 36, 4), (0, 48, 16), (0, 63, 1), (3, 0, 1), (3, 9, 1), (3, 10, 2), (3, 17, 1), (3, 18, 2), (3, 24, 1), (3, 27, 11), (3, 29, 1), (3, 30, 2), (3, 33, 1), (3, 34, 2), (3, 36, 1), (3, 48, 1), (3, 63, 11), (9, 0, 1), (9, 3, 1), (9, 10, 11), (9, 17, 1), (9, 18, 1), (9, 24, 25), (9, 27, 11), (9, 29, 25), (9, 30, 11), (9, 33, 1), (9, 34, 1), (9, 36, 1), (9, 48, 1), (9, 63, 11), (10, 0, 2), (10, 3, 2), (10, 9, 11), (10, 17, 1), (10, 18, 2), (10, 24, 26), (10, 27, 11), (10, 29, 11), (10, 30, 14), (10, 33, 1), (10, 34, 2), (10, 36, 2), (10, 48, 2), (10, 63, 11), (17, 0, 1), (17, 3, 1), (17, 9, 1), (17, 10, 1), (17, 18, 16), (17, 24, 16), (17, 27, 19), (17, 29, 25), (17, 30, 16), (17, 33, 1), (17, 34, 1), (17, 36, 1), (17, 48, 16), (17, 63, 19), (18, 0, 2), (18, 3, 2), (18, 9, 1), (18, 10, 2), (18, 17, 16), (18, 24, 16), (18, 27, 19), (18, 29, 16), (18, 30, 26), (18, 33, 1), (18, 34, 2), (18, 36, 2), (18, 48, 16), (18, 63, 19), (24, 0, 16), (24, 3, 1), (24, 9, 25), (24, 10, 26), (24, 17, 16), (24, 18, 16), (24, 27, 25), (24, 29, 25), (24, 30, 26), (24, 33, 1), (24, 34, 2), (24, 36, 4), (24, 48, 16), (24, 63, 25), (27, 0, 1), (27, 3, 11), (27, 9, 11), (27, 10, 11), (27, 17, 19), (27, 18, 19), (27, 24, 25), (27, 29, 25), (27, 30, 26), (27, 33, 1), (27, 34, 2), (27, 36, 1), (27, 48, 16), (27, 63, 31), (29, 0, 1), (29, 3, 1), (29, 9, 25), (29, 10, 11), (29, 17, 25), (29, 18, 16), (29, 24, 25), (29, 27, 25), (29, 30, 31), (29, 33, 1), (29, 34, 1), (29, 36, 4), (29, 48, 16), (29, 63, 31), (30, 0, 2), (30, 3, 2), (30, 9, 11), (30, 10, 14), (30, 17, 16), (30, 18, 26), (30, 24, 26), (30, 27, 26), (30, 29, 31), (30, 33, 1), (30, 34, 2), (30, 36, 4), (30, 48, 16), (30, 63, 31), (33, 0, 1), (33, 3, 1), (33, 9, 1), (33, 10, 1), (33, 17, 1), (33, 18, 1), (33, 24, 1), (33, 27, 1), (33, 29, 1), (33, 30, 1), (33, 34, 32), (33, 36, 32), (33, 48, 32), (33, 63, 39), (34, 0, 2), (34, 3, 2), (34, 9, 1), (34, 10, 2), (34, 17, 1), (34, 18, 2), (34, 24, 2), (34, 27, 2), (34, 29, 1), (34, 30, 2), (34, 33, 32), (34, 36, 32), (34, 48, 32), (34, 63, 38), (36, 0, 4), (36, 3, 1), (36, 9, 1), (36, 10, 2), (36, 17, 1), (36, 18, 2), (36, 24, 4), (36, 27, 1), (36, 29, 4), (36, 30, 4), (36, 33, 32), (36, 34, 32), (36, 48, 32), (36, 63, 38), (48, 0, 16), (48, 3, 1), (48, 9, 1), (48, 10, 2), (48, 17, 16), (48, 18, 16), (48, 24, 16), (48, 27, 16), (48, 29, 16), (48, 30, 16), (48, 33, 32), (48, 34, 32), (48, 36, 32), (48, 63, 55), (63, 0, 1), (63, 3, 11), (63, 9, 11), (63, 10, 11), (63, 17, 19), (63, 18, 19), (63, 24, 25), (63, 27, 31), (63, 29, 31), (63, 30, 31), (63, 33, 39), (63, 34, 38), (63, 36, 38), (63, 48, 55)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6670_aux

open PEqualNP.Outside.L_lib_6670_aux in
theorem PEqualNP.Outside.L_lib_6670 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2037786537 : Nat) + (2206142270 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
