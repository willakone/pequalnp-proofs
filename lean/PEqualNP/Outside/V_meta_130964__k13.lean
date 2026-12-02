import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130964__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem engine_credit_reused_merged_V_meta_127883__k14_derroeder : True := trivial
def s0_T : Nat := 12948046500200494
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 4095 4 12 4096 68736258049 281474976710655 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s0_P_3 : List (List Nat) := []
def s0_d_3 : List (List Nat) := decS s0_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_3 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16918030148870662856
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s1_P_3 : List (List Nat) := []
def s1_d_3 : List (List Nat) := decS s1_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 16782920098433788136
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128]
def s4_QM : List Nat := [1,2,4,16]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_3 : List (List Nat) := []
def s4_d_3 : List (List Nat) := decS s4_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7378697629483820646
def s5_R : List Nat := [0,1]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 2 2 4 5 15 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 1 [0x102]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 9114861777597660798
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0x2222222222222222,0x3030303030303030,0x4444444444444444,0x5050505050505050,0x8a8a8a8a8a8a8a8a],[0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0xaeaeaeaeaeaeaeae,0xb0b0b0b0b0b0b0b0,0xbabababababababa,0xc4c4c4c4c4c4c4c4,0xcececececececece,0xd0d0d0d0d0d0d0d0,0xdcdcdcdcdcdcdcdc,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 15 [0x3e91030a1032633,0xd90371431a9031a1,0x207932f9032c9032,0x9321893219938503,0x2169321b]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 15 = s6_d_2.length := by decide +kernel
def s6_P_3 : List (List Nat) := [[5,10,0,1,2,3,4,6,7,8,9,11,12,13,14]]
def s6_d_3 : List (List Nat) := decS s6_W 12 [0x2102942610421034,0x7210421044210494,0x1504210594210094,0x394210194821042,0x21]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decH s6_P_3 17 [0x9111909870065432,0x5949392]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := by decide +kernel
def s6_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def s6_d_4 : List (List Nat) := decS s6_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decH s6_P_4 12 [0x291909876543210]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 16765468383585691818
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,128,2048,8192,16384,32768]
def s7_QM : List Nat := [1,4,16,64,256,512,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e,0x2222222222222222,0x3030303030303030,0x3232323232323232,0x4444444444444444,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5f005f005f005f00],[0x7070707070707070,0x7700770077007700,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc8c8c8c8c8c8c8c8,0xcf00cf00cf00cf00,0xe0e0e0e0e0e0e0e0,0xecececececececec,0xee00ee00ee00ee00,0xeeeeeeeeeeeeeeee,0xf300f300f300f300,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfafafafafafafafa]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 15 [0x89431079432a104,0x104310843d910421,0x432049432e9042f9,0x2029432b90421069,0x2104354043a21043,0x2c91041a]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 15 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[13,0,1,2,3,4,5,6,7,8,9,10,11,12,14,15]]
def s7_d_4 : List (List Nat) := decS s7_W 12 [0x95320a1053210995,0xa95321039532100,0x32106534a2105321,0x1053214053210595,0x3210195321075352]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 15) (nx := s7_x_3) (decH s7_P_4 17 [0x3929190987654132,0x69590049]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 12 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 12) (nx := s7_x_4) (decH s7_P_5 13 [0x9291909087654321,3]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 570277004552308714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false),(868082074056920076,3,[0,3],false),(4919131752989213764,3,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s8_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xf000f000f000f00,0xffaaffaaffaaffaa,0xc8c8c8c8c8c8c8c8,0xfafafafafafafafa,0x5500550055005500,0x88cc88cc88cc88cc,0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0,0xfa00fa00fa00fa,0xfa00fa00fa00fa00,0xcc00cc00cc00cc,0x500050005000500],[0xf0a0f0a0f0a0f0a,0x5550555055505550,0xafaaafaaafaaafaa,0xcc00cc00cc00cc00,0xf5f0f5f0f5f0f5f0,0xfffafffafffafffa]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 6 [0x614454923450264,0x9144502094314394,1]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 6 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[0,1,7,8,2,3,4,5,6]]
def s8_d_4 : List (List Nat) := decS s8_W 18 [0x2614072615507235,0x1504923150731450,0x16950231395c9023,0x231795502385023,0x3150210940210985,0x2191502318950b92,0x2903145021914290,0x239915]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 6) (nx := s8_x_3) (decH s8_P_4 26 [0x8104608717015065,0x3303122024]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 18 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,1,2,11,19,8,10,3,6,4,5,7,9,12,13,14],[15,16,17,18,20]]
def s8_d_5 : List (List Nat) := decS s8_W 7 [0x3185502315072315,0x231595023a91502,0x231452902315]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 18) (nx := s8_x_4) (decH s8_P_5 53 [0x3952980190917010,0x695931495033716,0x5120102120231679,0x8406b9144a999089,4]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 7 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[0,1,3,4,5,6,7,8,9]]
def s8_d_6 : List (List Nat) := decS s8_W 1 [0x2314]
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 7) (nx := s8_x_5) (decH s8_P_6 11 [0x87650431021]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 251642468938679166
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(361700864190383365,3,[1,3],false),(1229782938247303441,3,[2,3],false),(71777214294589695,5,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[(1,1,2)]),(3,[]),(3,[(2,1,2)]),(3,[(3,1,2)]),(3,[(3,1,2),(1,3,0)]),(3,[(2,0,2)]),(3,[(0,1,2)]),(3,[(3,1,2),(3,3,0)]),(3,[(2,0,1)]),(3,[(0,1,2),(1,1,2)]),(3,[(0,0,1)]),(3,[(3,0,1),(1,3,2)]),(3,[(0,0,2)]),(3,[(3,0,2),(1,3,1)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(2,1,2),(1,3,0)]),(3,[(2,1,2),(3,3,0)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,8,9],[0,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,256,512]
def s9_QM : List Nat := [1,128,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 23 23 255 8 8 256 72340172838076673 18446744073709551615 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xfcfcfcfcfcfcfcfc,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfc00fc00fc00fc,0xf0c0f0c0f0c0f0c,0x3330333033303330,0xf0a0f0a0f0a0f0a,0x3322332233223322,0xfffcfffcfffcfffc,0xc0c0c0c0c0c0c0c0,0xcc88cc88cc88cc88],[0xf0a0f0a0f0a0f0a0,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xdcdcdcdcdcdcdcdc,0xf4f4f4f4f4f4f4f4,0xffc0ffc0ffc0ffc0,0xaa00aa00aa00aa,0x3c3c3c3c3c3c3c3c,0x4444444444444444,0x5050505050505050,0xaeaeaeaeaeaeaeae,0xbabababababababa,0xccc0ccc0ccc0ccc0,0xcfcecfcecfcecfce,0xeeeeeeeeeeeeeeee,0xf0c0f0c0f0c0f0c0],[0xf3f2f3f2f3f2f3f2,0xfafafafafafafafa,0xff0cff0cff0cff0c,0xff30ff30ff30ff30,0xc000c000c000c,0x30003000300030,0x3c003c003c003c,0xcc00cc00cc00cc,0xdc00dc00dc00dc,0xf000f000f000f0,0xf400f400f400f4,0x302030203020302,0xa0a0a0a0a0a0a0a,0x2222222222222222,0x3f2a3f2a3f2a3f2a,0x8888888888888888],[0xa0a0a0a0a0a0a0a0,0xaaaeaaaeaaaeaaae,0xaabaaabaaabaaaba,0xafaeafaeafaeafae,0xbbbabbbabbbabbba,0xcf8acf8acf8acf8a,0xf3a2f3a2f3a2f3a2,0xfca8fca8fca8fca8,0xffdcffdcffdcffdc,0xfff4fff4fff4fff4,0xf040f040f040f04,0xf3c0f3c0f3c0f3c,0x3310331033103310,0x333c333c333c333c,0x3f3c3f3c3f3c3f3c,0x5454545454545454],[0x5544554455445544,0x5550555055505550,0x888a888a888a888a,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0xa0a2a0a2a0a2a0a2,0xa2a2a2a2a2a2a2a2,0xaf8caf8caf8caf8c,0xb0b0b0b0b0b0b0b0,0xbbb0bbb0bbb0bbb0,0xbebebebebebebebe,0xc382c382c382c382,0xccfcccfcccfcccfc,0xf0fcf0fcf0fcf0fc,0xfc0cfc0cfc0cfc0c,0xfc30fc30fc30fc30],[0xfcecfcecfcecfcec,0xfcf8fcf8fcf8fcf8,0xfefefefefefefefe,0xff0aff0aff0aff0a,0xff22ff22ff22ff22,0xff3cff3cff3cff3c,0xff44ff44ff44ff44,0xff50ff50ff50ff50,0xff88ff88ff88ff88,0xff8aff8aff8aff8a,0xffa0ffa0ffa0ffa0,0xffa2ffa2ffa2ffa2,0xffaeffaeffaeffae,0xffbaffbaffbaffba,0xffeeffeeffeeffee,0xfffafffafffafffa]]
def s9_P_2 : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := decS s9_W 4 [0x929830420d354da3,0x7939836]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_2 1 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := by decide +kernel
def s9_P_3 : List (List Nat) := [[23,25,26,0,12,24]]
def s9_d_3 : List (List Nat) := decS s9_W 27 [0x840a930940b93194,0x4c95431329842339,0x45984504e945045b,0x9452698404692945,0x7918452398404793,0x14024a6945129845,0x43da4c9438407a79,0xc0d04340410de940,0x94021a1940435c4,0x19b0940132c4012a,0x28b1940234c40]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decH s9_P_3 14 [0x1222110503043]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 27 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[0,1,2,7,10,12,23,24,27,30,31,33,40,25,26,28],[29,32,34,35,36,37,38,39,44,45,46,47,48,49,14,16],[22,41,42,43]]
def s9_d_4_0 : List (List Nat) := decS s9_W 40 [0x570b9135025a3195,0x13502131b50c0213,0x1c50b9131b50c0b9,0x919502100d350213,0xa93508a13095023f,0x213fa5fb02135602,0x2a93fa5fb02a9350,0x5021ec3502133c50,0x9504233950130a09,0xb213552138504132,0x7a213502132b50e,0x5b5c95214024a135,0x426955045945021,0x5504791550423955,0x2184542185504129,0x550212b550eb2155,0x98950db21450db21,0x502cb155023]
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 27) (nx := s9_x_3) (decH s9_P_4 70 [0x3602025a61203610,0x9049170202706a70,0x8579698010259495,0x9290289190095690,0x90093b91912a9299,0x27a1303b9a9998]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := decS s9_W 40 [0x155019929502cb14,0x15021692955080d2,0x21502791395507a2,0x4345024a155070d,0x49045935043e94c9,0x8504130950459385,0x430956046a356213,0x460d23564238560,0xa357213850423195,0x4138570431957043,0x49213850450d1357,0x4901309549023195,0x1521d021470211a5,0x9579a213531d9a02,0x21460212a5023198,0x13541daa021501d0,0xa135013990956aa2,0x9ca560219b54906,0x13]
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 27) (nx := s9_x_3) (decH s9_P_4 54 [0x29d91d919c904240,0x8a039e950850c914,0x1e909395aa79399a,0xf91010f91041040,0x2a1a2a1a0a010a]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_2 : List (List Nat) := decS s9_W 9 [0x5021ab0956021ab5,0x549023a35021cc09,0xb502319ba570218b,0x195021bb1957021b,0x219c]
set_option maxHeartbeats 0 in
theorem s9_l_4_2 : LevelN true s9_T 4 s9_d_4_2 := levelStep_fast (nl := 27) (nx := s9_x_3) (decH s9_P_4 8 [0x24a3a4a13a20]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := ((s9_d_4_0 ++ s9_d_4_1) ++ s9_d_4_2)
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append (LevelN_append s9_l_4_0 s9_l_4_1) s9_l_4_2)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 89 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[0,1,2,3,5,6,8,11,9,15,13,87,88,89,7,16],[25,34,45,50,58,75,76,81,82,93,98,14,23,24,31,32],[33,40,41,42,43,48,51,52,53,54,55,56,61,64,66,68],[71,73,74,77,78,79,83,84,85,90,94,95,99,100,102,106],[108,12,21,26,27,28,29,30,35,36,37,38,39,44,46,47],[49,57,59,60,62,63,65,67,69,70,72,80,86,91,92,96],[97,101,103,104,105,107,109,110,111]]
def s9_d_5_0 : List (List Nat) := decS s9_W 40 [0x650216b5f0d02135,0x5b0d021357025a13,0x1340b9213550214b,0xd0213501fc340b9,0x1d0213570213f96d,0x608a213650217b51,0x550213b5a0d02135,0x3bc402a93402a913,0x2130a6e0d0213502,0x55042136521d9460,0x5950213295021339,0x218955042155021,0x5502169550219955,0x2955027915502139,0x21350421d955021,0x90d42136045934c9,0x6042136042136c60,0x423ea5604235]
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 89) (nx := s9_x_4) (decH s9_P_5 372 [0x1190101011911901,0x70102123a120102,0x102010217010107,0xcbc2a121ac792a4a,0xc79012121210210c,0x905a10ec79204a1d,0x120090100910910,0x106060102026a02,0x1697a10120120601,0xd00d69020fc8969,0xd891020202020101,0x8a0130d89217a020,0x6aa09a1020210202,0x9950d02199240dba,0x29960d106079a121,0x20ca801060aa6020,0xda301a901a90170d,0x280d2b1b0bfa31ea,0xa0d90d1214313b9,0xdb0d02050303b14,0x11910d0d14b0501c,0xd0215b2121191da2,0x76b2173bea17b9e0,0x906b2fa01f0d02,0xb062b901d1020092,0x10302620625b4b0,0x187b010ca803103,0x2109b8b8c7b11da9,0xd93c90102101010,0x130cb3bbab031313,0x3131321d10]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := decS s9_W 34 [0xb57041357042136,0x2135490421360413,0x213850421386490,0x2135021dc40211a4,0x60238959a0213504,0xc40212a470213896,0x13996aa02135021a,0x6021367013995602,0x6a136602137c651d,0x13ca649602136602,0x1309560213096602,0x702136040d213502,0x13a36702138c661d,0x13ba649702136702,0x1319570213196702,0x230d13502]
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 89) (nx := s9_x_4) (decH s9_P_5 234 [0xb1303031f930e910,0x331d01031fb3ebd,0x5202029c9e98b303,0xb9b1b31029349439,0xa293130302029fbc,0x9c0c0121f9d92bb,0xd14310301030141d,0x1481314340a1251,0x10201c1310a300c1,0x271d050161d0592c,0x1301a312c05351a0,0x12172101058033c0,0x1dd9494c504cab48,0xb059191d5c01a318,0x9040b1d2a1d5c49b,0x31313cc98a6a434,0x396c16cdb5802062,0xd1d7c10a30c1df94,0x1d2e1d7c39eb1590,0x1ce95a3a5053390f,0x303030]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 74 = s9_d_5.length := by decide +kernel
def s9_P_6 : List (List Nat) := [[0,1,2,4,18,20,43,3,5,6,67,17,19,24,25,27],[32,34,35,37,42,44,47,48,49,50,55,57,60,61,62,63],[64,65,72,74,75,79,80,23,26,28,29,30,31,33,36,38],[39,40,41,45,46,51,52,53,54,56,58,59,66,68,69,70],[71,73,76,77,78,81,82,83,84,85,86,87,88,89,90,91],[92,93,94,95,96]]
def s9_d_6 : List (List Nat) := decS s9_W 20 [0xb5025a13502136b5,0x37b50213f9502134,0x2133b508a2135021,0x1450213502130a50,0x21d940213d95502,0x8950421350215935,0x213502139950213,0xb57021350213ea56,0x2130]
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 74) (nx := s9_x_5) (decH s9_P_6 314 [0x121210149013ea01,0x29fa012959021212,0xb12b01b0b1016901,0xb010407941212143,0x1020202018901044,0x395b01020203999,0x9b08b17b6b01a901,0x9249051b95020205,0x2301c906323a9896,0xe9d923bb2023ab21,0xfb2eb3db2cb30af9,0x101063010301063,0x50c01d903011a063,0x21c010101012a010,0xa01071ae9c9022c0,0xa6a0175a4a3a1012,0xc6c15c4c193c78a7,0xba8aa10f9188c9a7,0xa009bc9aac9c080,0x9991da0091ca0901,0xa4a3a12dc12cc13b,0xd19fc0ec313caa,0x3131030d1320d10d,0x240d037959035a1,0xd3daba7a6a0250d,0xa0d90d80d1970d16,0x38a030301b0d0303,0x30]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 20 = s9_d_6.length := by decide +kernel
def s9_P_7 : List (List Nat) := [[4,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37],[38,39,40,41,42]]
def s9_d_7 : List (List Nat) := decS s9_W 1 [0x2134]
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 20) (nx := s9_x_6) (decH s9_P_7 21 [0x9291909087654321,0x9a99989796959493,0xb]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 13079773147199484
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (11574427654092267680,4,[1,3,4],true) := mkSlice (w := 5) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (11038065953290,3,[1,3],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (144680345676153346,3,[3,4],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (47851476196393130,5,[1,2,4],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (17361641481138401520,6,[4,3,1,0],true) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (12297829382473034410,8,[2,4,1,3],false) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(18446462603027742720,4,[0,1,2,3],false),(14757395258967641292,4,[4,3,0,2],true),(71776119077928960,3,[0,1,2],false),(14355442858917939,3,[0,2,4],false),(23925738098196565,3,[1,2,4],false),(361700864190383365,3,[1,3,4],false),(11574427654092267680,4,[1,3,4],true),(11038065953290,3,[1,3],false),(144680345676153346,3,[3,4],false),(47851476196393130,5,[1,2,4],false),(17361641481138401520,6,[4,3,1,0],true),(1085102592571150095,7,[1,0,4,3],false),(12297829382473034410,8,[2,4,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(8,[]),(3,[]),(1,[]),(4,[]),(0,[]),(10,[(3,0,2)]),(9,[]),(9,[(3,0,2)]),(9,[(1,0,2)]),(5,[]),(10,[]),(10,[(1,0,2)]),(11,[(3,2,3)]),(10,[(1,0,2),(0,1,4)]),(10,[(2,0,2)]),(10,[(1,0,1),(3,2,4)]),(9,[(2,1,2)]),(10,[(1,0,1)]),(10,[(1,0,1),(0,3,4)]),(10,[(1,0,2),(0,3,4)]),(10,[(1,1,2)]),(11,[(1,2,3),(0,1,4)]),(11,[(1,0,2)]),(9,[(0,1,2)]),(10,[(3,1,2)]),(10,[(1,0,2),(3,1,4)]),(11,[(1,0,2),(0,1,4)]),(9,[(3,0,2),(1,3,1)]),(11,[(1,0,3)]),(11,[(1,2,3),(3,0,4)]),(11,[]),(9,[(1,0,1)]),(10,[(3,1,2),(2,3,4)]),(12,[(2,1,2),(1,4,3),(1,0,5)]),(9,[(3,1,2)]),(11,[(1,2,3)]),(10,[(2,0,1)]),(10,[(0,0,2)]),(11,[(1,2,3),(3,2,3)]),(12,[(1,1,2),(2,2,3)]),(9,[(0,0,2)]),(9,[(0,0,1)]),(11,[(3,0,3)]),(11,[(1,0,2),(3,3,4)]),(9,[(3,0,1)]),(11,[(1,0,3),(3,2,4)]),(12,[(1,2,3),(1,1,2)]),(9,[(2,0,2)]),(11,[(1,0,3),(3,0,3)]),(12,[(1,1,3),(1,2,4)]),(9,[(3,0,2),(3,3,1)]),(12,[(1,1,2),(3,3,4)]),(10,[(2,1,2)]),(11,[(1,0,3),(1,0,2)]),(11,[(1,0,3),(1,2,4)]),(12,[(1,1,2),(1,0,3)]),(12,[(1,2,3),(3,1,2)]),(12,[(1,1,3),(3,2,4)]),(11,[(1,2,3),(0,1,4),(3,2,3)]),(10,[(3,0,1)]),(10,[(0,1,2)]),(12,[(1,1,3),(0,2,4)]),(12,[(1,1,3),(2,2,4)]),(10,[(2,1,2),(3,4,3)]),(10,[(1,0,1),(0,2,4)]),(11,[(1,0,3),(1,0,2),(0,1,5)]),(12,[(0,1,2),(1,0,3)]),(11,[(3,2,3),(1,4,0)]),(12,[(1,2,3),(1,1,2),(3,3,5)]),(12,[(1,1,2),(1,0,3),(3,3,4)]),(12,[(2,1,2),(1,1,3)]),(6,[]),(9,[(2,0,1)]),(11,[(3,0,3),(1,4,2)]),(10,[(0,0,2),(1,1,4)]),(11,[(1,0,2),(0,1,4),(3,2,3)]),(12,[(1,1,2)]),(12,[(1,1,3)]),(11,[(3,0,3),(3,4,1)]),(12,[(1,0,3),(3,1,2)]),(12,[(1,0,3),(2,1,2)]),(11,[(1,0,2),(0,3,4)]),(12,[(1,1,3),(3,0,4)]),(11,[(1,0,3),(1,2,4),(0,1,5)]),(12,[(0,1,2),(1,3,4),(1,0,3)]),(12,[(1,1,2),(2,1,3)]),(9,[(2,0,2),(3,3,1)]),(10,[(0,1,2),(1,1,2)]),(12,[(1,0,3)]),(12,[(1,1,2),(1,3,4)]),(12,[(3,0,2),(1,1,3),(3,2,5)]),(12,[(1,2,3),(1,4,1),(3,0,5)]),(12,[(2,2,3),(1,1,2),(3,4,5)]),(10,[(0,0,2),(2,3,4)]),(12,[(0,1,2),(1,0,3),(3,4,5)]),(12,[(1,1,2),(1,0,3),(0,5,4)]),(12,[(1,1,2),(3,0,4),(1,5,3)]),(12,[(1,1,3),(3,2,4),(1,0,5)]),(12,[(2,2,3)]),(12,[(1,2,3)]),(12,[(0,1,2)]),(12,[(3,1,2)]),(12,[(2,1,2)]),(12,[(2,1,3)]),(12,[(2,2,3),(1,1,4)]),(12,[(2,2,3),(2,1,4)]),(9,[(1,1,2)]),(12,[(0,1,2),(1,3,4)]),(12,[(1,1,2),(1,1,3)]),(12,[(2,1,2),(1,4,3)]),(12,[(1,0,3),(2,4,1)]),(11,[(1,0,3),(1,0,2),(0,3,5)]),(12,[(3,0,1),(1,2,3),(3,4,5)]),(12,[(1,1,2),(1,0,3),(0,1,5)]),(12,[(1,0,3),(3,2,4),(1,5,1)]),(12,[(1,1,3),(3,2,4),(2,0,5)]),(12,[(1,1,3),(3,2,4),(1,2,4)]),(12,[(0,1,2),(1,1,2),(3,4,5)]),(12,[(1,0,2)]),(12,[(2,0,3)]),(12,[(1,0,1)]),(12,[(3,0,2),(1,4,3)]),(12,[(3,0,2),(1,1,3)]),(12,[(1,2,3),(2,1,2)]),(12,[(1,2,3),(1,0,4)]),(12,[(1,2,3),(3,0,4)]),(12,[(1,2,3),(1,0,1)]),(12,[(1,2,3),(3,0,1)]),(12,[(1,2,3),(1,1,4)]),(12,[(1,2,3),(3,1,4)]),(12,[(1,2,3),(2,1,4)]),(12,[(1,1,2),(2,0,3)]),(12,[(1,1,2),(3,0,4)]),(11,[(1,0,2),(3,2,3)]),(12,[(1,0,3),(3,2,4)]),(12,[(1,0,3),(0,1,4)]),(12,[(3,0,1),(1,4,3)]),(12,[(1,0,2),(1,1,3),(3,2,5)]),(12,[(1,1,3),(3,0,2),(3,5,4)]),(12,[(1,2,3),(2,1,2),(1,5,0)]),(12,[(1,2,3),(3,0,1),(1,5,2)]),(12,[(1,2,3),(3,1,4),(1,5,0)]),(10,[(0,0,2),(2,1,4)]),(12,[(1,1,2),(1,0,3),(2,5,1)]),(12,[(1,0,3),(1,1,2),(2,4,5)]),(11,[(3,2,3),(1,0,2),(3,3,5)]),(12,[(1,0,3),(3,1,2),(3,5,4)]),(12,[(1,0,3),(2,1,2),(3,5,4)]),(12,[(1,0,3),(2,4,1),(1,5,2)]),(12,[(1,0,3),(0,2,4),(3,1,4)]),(12,[(1,1,2),(1,0,3),(3,3,4),(0,1,5)]),(12,[(1,0,3),(1,1,2),(3,3,5),(3,1,4)]),(12,[]),(12,[(3,0,2)]),(12,[(3,0,1)]),(10,[(0,0,1)]),(12,[(1,0,2),(1,1,3)]),(12,[(3,0,2),(1,4,1)]),(12,[(1,2,3),(0,1,4)]),(12,[(1,1,2),(1,0,4)]),(11,[(1,0,2),(2,3,4)]),(12,[(3,1,2),(1,4,0)]),(12,[(3,1,2),(1,4,3)]),(12,[(3,1,2),(1,1,3)]),(12,[(2,1,2),(1,4,0)]),(12,[(1,0,3),(0,2,4)]),(12,[(3,0,1),(1,4,2)]),(12,[(1,1,3),(1,0,4)]),(12,[(2,1,3),(1,4,2)]),(12,[(3,0,2),(1,4,3),(1,5,1)]),(12,[(3,0,2),(1,4,3),(2,5,1)]),(12,[(3,0,2),(1,4,1),(3,3,5)]),(12,[(1,2,3),(2,1,2),(1,5,3)]),(12,[(3,0,1),(1,2,3),(1,4,5)]),(9,[(2,0,2),(1,1,3)]),(12,[(1,2,3),(2,4,1),(2,0,5)]),(12,[(1,2,3),(2,1,4),(1,5,0)]),(11,[(1,0,2),(2,3,4),(3,5,1)]),(12,[(3,1,2),(1,4,0),(1,1,3)]),(12,[(3,1,2),(1,4,3),(1,0,5)]),(12,[(3,1,2),(1,4,3),(1,1,3)]),(12,[(2,1,2),(1,0,3),(3,1,5)]),(12,[(1,0,3),(0,2,4),(1,5,1)]),(12,[(1,0,3),(3,2,4),(0,1,4)]),(12,[(1,0,3),(0,1,4),(1,2,5)]),(12,[(3,0,1),(1,4,2),(2,5,3)]),(12,[(3,0,1),(1,4,3),(3,2,5)]),(12,[(1,1,3),(2,2,4),(1,5,0)]),(12,[(1,1,3),(1,0,4),(3,2,5)]),(12,[(1,1,3),(3,0,4),(1,5,2)]),(12,[(1,2,3),(0,4,1),(1,1,4),(3,5,6)]),(12,[(1,1,3),(0,2,4),(1,2,4)]),(12,[(2,1,2),(1,4,3),(1,0,5),(3,1,6)]),(12,[(1,0,3),(0,2,4),(3,1,4),(1,6,2)]),(12,[(0,1,2),(1,1,2),(3,4,5),(1,0,6)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,13,14,17,18,19,21],[0,1,11,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,512,1024,4096,8192,16384,131072,262144,524288,2097152]
def s10_QM : List Nat := [1,2,2048,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 197 197 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0xffccffccffccffcc,0xffffccccffffcccc,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00,0xffffff00ffffff00,0xcc00cc00cc00cc,0x3333000033330000,0x3333330033333300,0xcccc0000cccc,0xfff00000fff00000],[0xff33ff00ff33ff00,0xaa22aa22aa22aa22,0xff00cc00ff00cc,0xfff00000fff0,0xff000000ff0000,0x3333cccc3333cccc,0xaa22aa00aa22aa00,0x3330333033303330,0xcccc0000cccc0000,0xf000f000f000f0,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0xf3f3f0f0f3f3f0f0,0xffffffccffffffcc,0xc0c0c0c0c0c0c0c,0x2222aaaa2222aaaa],[0xfff3fff0fff3fff0,0xf0f00000f0f0000,0xffccff00ffccff00,0xccc0fff0ccc0fff0,0x2222888822228888,0xf0f0fcfcf0f0fcfc,0xffff00ccffff00cc,0xaaaaaa88aaaaaa88,0xfcfcfcfcfcfcfcfc,0xffcc0000ffcc,0x3300330033003300,0xf3f3f3f0f3f3f3f0,0xff330000ff330000,0xff33cc00ff33cc00,0xff00ffccff00ffcc,0xfff03330fff03330],[0xff000000ff00,0x33000000330000,0x88aa88aa88aa88aa,0xccffccccccffcccc,0xf3f3fcfcf3f3fcfc,0xffc0fff0ffc0fff0,0xf0f0c0c0f0f0c0c,0xff00cc00ff00cc00,0xff000000ff000000,0xffff3300ffff3300,0xfffff0f0fffff0f0,0x88aa888888aa8888,0xaa228800aa228800,0xff0fff00ff0fff00,0xfff0ccc0fff0ccc0,0xff0cff0cff0cff0c],[0xffcc0000ffcc0000,0xcc00cc00cc00cc00,0xccccfffcccccfffc,0xfff3fcf0fff3fcf0,0xfffcccccfffccccc,0xcc000000cc,0xffff0000ffff00,0xf0f0f000f0f0f00,0x444444cc444444cc,0xffccccccffcccccc,0xffff3330ffff3330,0xf000f000f000f00,0xeeeeeecceeeeeecc,0x3300cc003300cc,0xc000f000c000f0,0xf0c0f0c0f0c0f0c],[0x3330fff03330fff0,0x333333cc333333cc,0xc0c0c0f0c0c0c0f0,0xccc03330ccc03330,0xcfcfcccccfcfcccc,0xf0f0fff0f0f0fff0,0xf3f0f3f0f3f0f3f0,0xfff0ff30fff0ff30,0xfff3f0f0fff3f0f0,0xaa000000aa0000,0xaa008800aa0088,0xaaaa8800aaaa8800,0xfffcfffcfffcfffc,0x333000003330,0x22aaaa0022aaaa,0xaaaaaa00aaaaaa],[0x33cc33cc33cc33cc,0xaaaaaa22aaaaaa22,0xccccffccccccffcc,0xcccf0000cccf0000,0xf3f30000f3f30000,0xffffcc00ffffcc00,0xccccc000ccccc,0x33ffcc0033ffcc,0xf300f000f300f0,0xfc00fc00fc00fc,0x3300ff003300ff00,0x3333ff003333ff00,0x333f0000333f0000,0xc0c0ccccc0c0cccc,0xc0c0f0f0c0c0f0f0,0xf0f03030f0f03030],[0xffcc3300ffcc3300,0xfff3ff00fff3ff00,0x330000003300,0xaa88aa00aa88aa,0xcccccc00cccccc,0xff00f000ff00f0,0xf0f0f0c0f0f0f0c,0x2222aa002222aa00,0x3303330033033300,0x33f333f033f333f0,0x5550777055507770,0xaaaa8880aaaa8880,0xaaaa888aaaaa888a,0xcc00cccccc00cccc,0xcc00ff00cc00ff00,0xcccc000ccccc000c],[0xcfcccfcccfcccfcc,0xf0f0f0fcf0f0f0fc,0xf0f0fffcf0f0fffc,0xf0f3f0f0f0f3f0f0,0xfafaf8f8fafaf8f8,0xfcf0fcf0fcf0fcf0,0xff003300ff003300,0xff0fff0cff0fff0c,0xff30ff30ff30ff30,0xff33ffccff33ffcc,0xfff0f0f0fff0f0f0,0xfff0fffcfff0fffc,0xffff0c0cffff0c0c,0xffffccc0ffffccc0,0xfffffff0fffffff0,0x2288aa002288aa],[0xc0fff000c0fff0,0xccfffc00ccfffc,0xee00cc00ee00cc,0xf033f000f033f0,0xf300fc00f300fc,0x2222220022222200,0x2222aaa22222aaa2,0x3330000033300000,0x33ff00cc33ff00cc,0x8888880088888800,0xaa008800aa008800,0xaaa2aaa0aaa2aaa0,0xaaaaaaa0aaaaaaa0,0xc0c0c0ccc0c0c0cc,0xc0ccc0ccc0ccc0cc,0xccc0ccf0ccc0ccf0],[0xcccc00cccccc00cc,0xccccff00ccccff00,0xcccfcc00cccfcc00,0xcfcfcfcccfcfcfcc,0xf0f0f3f0f0f0f3f0,0xf0f3f0fcf0f3f0fc,0xf3f3f300f3f3f300,0xfaf2faf0faf2faf0,0xffaaff88ffaaff88,0xffc0ffccffc0ffcc,0xffcfffccffcfffcc,0xffd0fff0ffd0fff0,0xfff0ff00fff0ff00,0xfff3fffcfff3fffc,0xffff0f00ffff0f00,0xfcccc000fcccc],[0x22002200220022,0x2200aa002200aa,0xc000cc00c000cc,0xcc000000cc0000,0xcf00cc00cf00cc,0xf0ccfc00f0ccfc,0xfc00cc00fc00cc,0xff00c000ff00c0,0xa0a08080a0a0808,0xa0a0a000a0a0a00,0xc0f0c0c0c0f0c0c,0xf030f000f030f00,0xf0f0c000f0f0c00,0x2200aa002200aa00,0x3333030033330300,0x3333333033333330],[0x3333ffcc3333ffcc,0x3333fff03333fff0,0x333f3300333f3300,0x33f300f033f300f0,0x3f3f3f0c3f3f3f0c,0x50d050f050d050f0,0x8822880088228800,0xa2a2a8a8a2a2a8a8,0xaa22aa20aa22aa20,0xaa22aa88aa22aa88,0xaa22aaaaaa22aaaa,0xaaa2aa00aaa2aa00,0xaaaa88aaaaaa88aa,0xaaaaaa08aaaaaa08,0xcc0ccc00cc0ccc00,0xcc33cc00cc33cc00],[0xccccccc0ccccccc0,0xcceecccccceecccc,0xccff0000ccff0000,0xdddcfffcdddcfffc,0xf0f0ff00f0f0ff00,0xf2f2f2f0f2f2f2f0,0xf2f2f8f8f2f2f8f8,0xf3f0fff0f3f0fff0,0xf3f3fff0f3f3fff0,0xfafafaf0fafafaf0,0xfcfcfc00fcfcfc00,0xff33ff30ff33ff30,0xff44ffccff44ffcc,0xffdd0000ffdd0000,0xfff0fcf0fff0fcf0,0xfff30000fff30000],[0xfffc00ccfffc00cc,0xffffaa00ffffaa00,0xfffffcfcfffffcfc,0xffffff0cffffff0c,0x888800008888,0xaa220000aa22,0xccc00000ccc0,0xcfcc0000cfcc,0xfcfc0000fcfc,0xff0c0000ff0c,0xfffc0000fffc,0xc333c000c333c,0xf000c000f000c,0x22aa880022aa88,0x30fffc0030fffc,0x33330000333300],[0x33cccc0033cccc,0xaa888800aa8888,0xaaaa0000aaaa00,0xc030f000c030f0,0xcccc0000cccc00,0xf0003000f00030,0xf000fc00f000fc,0xf0fffc00f0fffc,0xf3000000f30000,0xff000c00ff000c,0xff33cc00ff33cc,0xffcccc00ffcccc,0xc0cff0c0c0cff0c,0xcff0c0c0cff0c0c,0xf00cfcc0f00cfcc,0xf0c0c0c0f0c0c0c],[0xf0f000c0f0f000c,0xf0f03000f0f0300,0xf0f0fcc0f0f0fcc,0xf0f3f0c0f0f3f0c,0xf0fffcc0f0fffcc,0xf3f0f0c0f3f0f0c,0xfcf00cc0fcf00cc,0x2222000022220000,0x2222aa222222aa22,0x222aaaaa222aaaaa,0x3300ffcc3300ffcc,0x3333303033333030,0x333333f0333333f0,0x33c033f033c033f0,0x33c333cc33c333cc,0x33ff000033ff0000],[0x3f0f33003f0f3300,0x3f330f003f330f00,0x3f3f33003f3f3300,0x44cc44cc44cc44cc,0x545454fc545454fc,0x5500770055007700,0x555055f0555055f0,0x55f077f055f077f0,0x666666cc666666cc,0x8822882288228822,0x888c880c888c880c,0x88aa88a888aa88a8,0xa8aa8888a8aa8888,0xaa220000aa220000,0xaa2aaa22aa2aaa22,0xaaaa8a88aaaa8a88],[0xaaaaa8a8aaaaa8a8,0xaaaabb88aaaabb88,0xaaeeaaccaaeeaacc,0xaeaeae0caeaeae0c,0xbbaabb88bbaabb88,0xc0c0c030c0c0c030,0xc0c0c0fcc0c0c0fc,0xc0c0ccfcc0c0ccfc,0xc0c0f3f0c0c0f3f0,0xc4c4c4ccc4c4c4cc,0xcc330000cc330000,0xcc44cccccc44cccc,0xccc00000ccc00000,0xcccc0c00cccc0c00,0xccccc0c0ccccc0c0,0xcccf3330cccf3330],[0xccf3ccf0ccf3ccf0,0xccffccfcccffccfc,0xcececccccececccc,0xcecececccecececc,0xcf00cc00cf00cc00,0xcf0fcc00cf0fcc00,0xcfcc0f00cfcc0f00,0xddccffccddccffcc,0xdddcddfcdddcddfc,0xeecccccceecccccc,0xeeeecccceeeecccc,0xf0c00030f0c00030,0xf0c0ffccf0c0ffcc,0xf0c0fffcf0c0fffc,0xf0f00030f0f00030,0xf0f03330f0f03330],[0xf0f0f3c0f0f0f3c0,0xf0f0f8f8f0f0f8f8,0xf0f0ffccf0f0ffcc,0xf0f30000f0f30000,0xf0f3f3f0f0f3f3f0,0xf0f3fffcf0f3fffc,0xf0ff0000f0ff0000,0xf0ffc0ccf0ffc0cc,0xf2f0faf0f2f0faf0,0xf2f2f0f0f2f2f0f0,0xf3f33300f3f33300,0xf3f3f330f3f3f330,0xf3f3f3c0f3f3f3c0,0xf3f3f3fcf3f3f3fc,0xf5f0f7f0f5f0f7f0,0xfaf0f8f0faf0f8f0],[0xfaf2f0f0faf2f0f0,0xfcf0fcfcfcf0fcfc,0xfcf0fff0fcf0fff0,0xfcf3f0f0fcf3f0f0,0xfcfc0000fcfc0000,0xfcffccccfcffcccc,0xff00ccccff00cccc,0xff00fffcff00fffc,0xff0c0c0cff0c0c0c,0xff0fffccff0fffcc,0xff3fff0cff3fff0c,0xffccff0cffccff0c,0xffccffc0ffccffc0,0xffcfff00ffcfff00,0xfff0f3f0fff0f3f0,0xfff33330fff33330],[0xfffc0000fffc0000,0xfffc3330fffc3330,0xfffcfcfcfffcfcfc,0xfffcff00fffcff00,0xfffcfff0fffcfff0,0xffff0022ffff0022,0xffff00fcffff00fc,0xffff0808ffff0808,0xffff0f0cffff0f0c,0xffff33ccffff33cc,0xffff8800ffff8800,0xffffc0ccffffc0cc,0xffffcfccffffcfcc]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 12 [0x407a2d7d40ac63c4,0xa42a0d399412a0d8,0xd4046d1ba412a0db,0xd401c5dba401bab4,0x94691a8d8405ba40,0x26d2d9a94cb2d9a]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 12 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[0,5,2,198,202,60,197,205,199,200,201,203,204,206,207,10],[108,153,196,208]]
def s10_d_4_0 : List (List Nat) := decS s10_W 40 [0x3a221d5082d429b5,0x43c50a0e2371d501,0x23c50ac64b35064b,0x68950ac123c5013a,0x898b505689e95705,0x9614850568295052,0xe0d6b63556961856,0x62d95031d1464d50,0x142ea507a62d9505,0x695d350561a09569,0x62a09505609e9505,0x9a20950560949505,0x209a955696209505,0x92399556912ea556,0xe1d5142e1d4ad556,0x12fd23e1d51cfd23,0x7a12d95014fd235,0xf0d189505289995,0x8974d553b289b957,0x189501289f1d5012,0x549d289570ac]
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 12) (nx := s10_x_3) (decH s10_P_4 10 [0x1205121606]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := decS s10_W 40 [0x12aa8957013a895,0x5ab28950bc14895,0x89b9a95569289b95,0xd182950bc5189552,0x29523b92974d50f0,0x2950ac18295013a8,0x3570ac13c50ac13c,0x956914829570cb4b,0x1a3b929a95569182,0x522c295011a384d5,0x7929b507942d7d50,0xd3507929b50d507a,0x507a2d91b507a268,0x79234cd50797ed23,0x59a2850526a9950,0x1bb2ba5052340d5,0x14209c95012a0d35,0x55128c951bb28c95,0x5523c9995712a0d3,0xb2c9ba51d8d2c9ba,0xe7dc95512c9ba51b,0x1bb2]
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 12) (nx := s10_x_3) (decH s10_P_4 15 [0x909880333310612,0x19]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := decS s10_W 40 [0x3c9b4d546d123c95,0x23c9514208dc9512,0xc95523c940d51c5d,0xa501bb8c9512a0d3,0x1d8dc9ba5701bbb,0x1bbba401bbc9ba5,0x4ba40d5004d14ba5,0xe7dc95051c9ba501,0x4d5046d13c9501bb,0x501408dc95013c9b,0x53c940d501c5d3c9,0xd2e2d501a0d3c950,0x8a4d5012aa8501f8,0x28995569eb285052,0x815d50528ecd5569,0xd505213d11d55692,0x52811da955692811,0x912813d5051a8d85,0x9128e95121a8a956,0x7a1d9502aa39956,0x3e999521a399a957,0x5c23a4d5692]
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 12) (nx := s10_x_3) (decH s10_P_4 20 [0x4477394294990192,0x4949089703929]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := decS s10_W 40 [0x1ca2d9501cac9ba5,0xd2a2d401edd34950,0xc9ba505b42d950e0,0x9c957a123c9513a2,0x339512aa3c95142d,0x9561e12339512a0d,0x7a1d959501bbba5,0xcb12d950cb792d95,0xb7923a950cb2d940,0x2aad950cb1225d5c,0x2d95026d792d9501,0x2d95142d9a95012b,0x47a12d9a957a69d1,0x556912d95026d2d9,0x507a12ea5512d9a9,0x12aa387d507a2399,0x2aa33d510d12aa35,0x2332d5012aa09501,0x95121a23da9510d1,0x21a09a9521a3e6da,0x6ed235019c32ad51,0x691209e9551]
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 12) (nx := s10_x_3) (decH s10_P_4 5 [0x5a959590]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := decS s10_W 26 [0x20994d501265d095,0xc01d50539d209505,0xa950588d2095052f,0x51fed095520901d,0x69122c5051091dd5,0x903d5019c3d1d55,0x5cd5006d42095012,0xdc50fb2b20950143,0x950bfd23dc502b23,0xcb20949502b209b,0x40e380d50142fcd5,0x81d501cdd380d501,0x3501ddd3495012b2,0x5012b380d50120e2,0x190d380d]
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 12) (nx := s10_x_3) (decH s10_P_4 4 [0x79695]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((((s10_d_4_0 ++ s10_d_4_1) ++ s10_d_4_2) ++ s10_d_4_3) ++ s10_d_4_4)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_4_0 s10_l_4_1) s10_l_4_2) s10_l_4_3) s10_l_4_4)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 186 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[0,1,2,5,3,11,20,21,15,4,10,35,27,18,17,34],[23,29,206,60,73,207,224,6,9,52,77,88,204,220,230,7],[16,25,40,50,67,89,205,218,219,231,232,237,253,265,313,323],[347,373,13,119,200,201,208,209,210,212,213,215,217,221,222,229],[234,240,241,242,246,251,252,255,256,260,263,264,267,268,270,272],[277,292,301,302,310,311,314,315,326,329,330,331,332,335,338,353],[356,360,368,370,28,33,66,70,71,93,94,95,113,115,118,152],[197,198,202,203,211,214,216,223,233,235,236,238,239,243,244,245],[247,248,249,254,257,258,259,266,269,274,275,281,283,284,286,287],[288,289,290,296,298,299,300,304,305,306,307,309,312,316,317,318],[319,320,321,322,324,325,327,328,333,337,339,340,342,343,344,346],[349,350,351,352,355,357,358,359,361,362,365,366,367,369,371,374],[375,378,379,381,382,42,45,62,65,85,99,110,147,153,192,193],[194,195,199,225,226,227,228,250,261,262,271,273,276,278,279,280],[282,285,291,293,294,295,297,303,308,334,336,341,345,348,354,363],[364,372,376,377,380]]
def s10_d_5_0 : List (List Nat) := decS s10_W 40 [0x20902d601fa42d96,0x9601434902d6014,0x1fa40949601fa42a,0x9bcd60119d420960,0x99606c1428601420,0x60796c423606c423,0x6c142096011e1423,0x4248d606c1434960,0x4236014248d506c1,0x601b1d429b6082d6,0x1b1d42360110e423,0x28d6082d4231b60c,0x6014228d5082d142,0x130e4236061485a,0x43495a60142ea5a6,0x95a60149b395a601,0x601d5d420960142d,0x9495a60142a095a,0x7d60142add096014,0x143b7d49601423b,0x1c3d28501422c5a6,0xd37d6014221d3960,0x141fd221d6014221,0x14221d8a60]
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 36 [0x603827ba27959649,0x72df7d4108d65949,0x5796200936072d84,0x282d159]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := decS s10_W 40 [0xdd71d5c1d013a236,0x602e042371d60420,0x64b4350421ed371d,0xb13a236063a8c350,0x423c601423c39604,0xb123601423c504b1,0x2895706148960ac4,0x2896064289b96056,0x360142898b64a014,0x9606148296da0562,0x60563e9296705632,0x642092960523298b,0x6482950142ea2960,0x1426a6706146a60,0x143c960614f9864a,0x377d60142f9ea606,0x280a605612860142,0x990a605623996061,0x48db60142ea50623,0x64899506eb485061,0x1b3d486000d14850,6]
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 69 [0x9209cbbb98d2082d,0xa2dbb92d209292d0,0xada23a3cb2a2d353,0x9319499269239943,0x214dac1dc9f93a2c,0xd3e1d03092319199,0x109142c91080302]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := decS s10_W 40 [0xa50561850561486,0x8a60614860d60618,0x436067c148606148,0x13605c6143676961,0xdb6055c613675696,0x67061451d606eb43,0x14264d5061437ad,0x79435960613a3596,0x63595072d1ca3506,0x1436061464d50e0d,0x606b61436031d72d,0xd506b6135056b613,0x6081e614360613c6,0x123f1d6061a3d359,0x42d96013a230b606,0x230a605679236061,0x236067942d960679,0x6792350d607a679,0x6123a7d60612aa36,0x5142ea6056420960,0x6914236054239960,0x4a]
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 52 [0x1baeb1bac931dbba,0x32d1eb32ddb3e1d2,0xab2db2d41fb42453,0x1c10c0c08141fb42,0x1c2d57920891cf9,0xc2d1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := decS s10_W 40 [0x11a3a96190561a36,0x3e96056f3d3e9606,0x96069613e9619056,0x3605620951905620,0x960562a35190562a,0x19059a2361905634,0x195696236059a235,0x51251d5195623a96,0x512ea505612ea60,0x4a56912360523995,0xbc5613651238ba96,0x2ea0a50612ea0a60,0x4251d60123ead501,0xd6014235ad6031d1,0x434960d60142ea60,0xcbd6042360d99601,0xa6019fd423601423,0x1423bbd60142ea8,0x140949606142a096,0x42096064209b9606,0x9609a142096197c1,0x6142c50642a3b]
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 58 [0xeaaa1aa3cd2d242c,0x4c07913c2c304afa,0xafa41aa42c7dea5c,0x2d5310409a5c4c04,0x2a8d9e2d1d90191e,0x914afaeae90915]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := decS s10_W 40 [0x142ea64a014251d6,0xe1d501423e1d607c,0xd60142ead2d61423,0x23d2d996014349d2,0x30b60193d238b604,0xd9601422c501a3d2,0x2360142d95079142,0x6da051289607a791,0x4289b9619da14289,0x4896014289996da1,0x96053b12896703b1,0xd128950f0d3b128,0x428960791428960f,0x63b14289b96193b1,0x143c296704b1489,0x51892960143c2957,0x929605f3d1289670,0x5289b929605189e,0x89492960142d9296,0x896014ab89296014,0x49d142896c1e0142,0xe28950528976d50,0x89396701423c6017,0x7014]
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 63 [0xd58da8d080302d03,0x36c010d8d84c8db8,0x1b9940b5a25a406c,0xf97c690b20bf2d69,0x1d53a32303d1b269,0x213d3191b995adac,0x2b2323213d3]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := decS s10_W 40 [0x3a28939670512896,0x289396013a289501,0x2896054289b96051,0x96014289a9606914,0x605289b95051289e,0x51289a9605691289,0x42896014289c2d60,0x496190142d9604c1,0x1904289b96014289,0x51218d5014ab2896,0xb9296da0f0d12360,0x36052399296da523,0xda6914236da013a2,0x51281d5da5691236,0xd1329603b1482960,0xd653b23b929670f0,0x23f1d29601232974,0x4209653b123a9601,0x29604b14286193b1,0x9605128296014839,0x4b1482967013a32,0x143c29670ac13296,0xac4b1329604b]
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 85 [0x7c692b22b5a33a23,0xa24933d223d69994,0x443dac9c32998c3d,0xc23269269ac499c2,0x53d015431d95a198,0xf2d0a63d1b53d0b2,0xbc027209287c063d,0x20912dbc2bc93192,0x3dbb12d73d03d73d,0x83dcb28]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := decS s10_W 40 [0xac4b136704b143c6,0x3db6704b13aad670,0x960148db29604b14,0x514829601b3d482,0x60180a2950518295,0x6914329601488a29,0x91329605c1432967,0x3296055c13296756,0x4d606b13295056b1,0x12aa3296013a23f,0xd14236423b929a96,0x84d60bc143296079,0x6051a3b929601423,0xe9b9296011a329a9,0x29606913e9296053,0x56923b929605ab23,0xd51236523b929a96,0x84d60bc513296079,0x60143f2d29605123,0x42a0929607914209,0xd296014094929601,0x12b34929601429d,0x2c2960190d349296,0x142]
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 53 [0x3191cce8d93d93d2,0x4dccc1212dc132c9,0x3d3b2033d1223d0a,0xc109cd9ecf98c3ba,0xd06a3d02a43d23ba,0xec09319352d68]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := decS s10_W 40 [0x1ca29b50142c295,0x79429b5013a29b5,0x1d0d28501d0d26a5,0x2fdd350d0d239950,0x3a2360c01426a601,0xdd50c012b2360c01,0x60794268d360142b,0x79231b607942d91b,0xa5079231b50d607a,0x501e8d26a5059a26,0x1270d6a605212d6a,0xa47d501ffd26a505,0xba60526a86d50526,0x26a60142ba570142,0x6a601426a9967051,0x61905126a60512e9,0x142e2d605126aa9,0x2496a60142e2d519,0x359501c0d26a5014,0x86059a2370d6059a,0x967059a23609a142,0x142340d609a4239]
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 59 [0xb3df9fc891309319,0xdfcd3dfc10a14c3d,0x9d00df8dd3db3d00,0x303030304040c3d0,0x22d3010d10d3035,0x84b41020d20d1201,0x4b0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := decS s10_W 40 [0x59a23e967059a35,0x70d12d6059a23a96,0x9651233970d60523,0xa60512f98601428c,0x1bb23c960142c9b,0x5123c96004d14236,0xf93996191423c960,0x8c957142f9096052,0xc9ba67512f986142,0xc9671bb23c967142,0xa51423c999675123,0x961bb23c95142c9b,0x23c940d604d1423c,0x12370d65123c9514,0x48c95752f9399675,0xb3c967014c9ba601,0x3c95014c9ba5701b,0xd6004d143c9601bb,0x50513c950143c940,0x512f909605120cd,0x2de2d601420922d6,0x1f8d2322d601422]
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 105 [0x3d020d342d070410,0xd84b3030803e3de,0x8d10df1d4b1040d3,0xd50d209f3d240d2,0xd60d450d19df3d5,0x4d14d04d229dab26,0x70d59d49d70d39d0,0x70d24d414d24d69d,0xd010134d060d279d,0x54dab89d34d44d44,0x54d94d84d74d64d0,0xd74da9d80d99d64d,0x4da4d84dc9d80db9,0xa3490d9d80da4d19,0xb4db4d0604]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := decS s10_W 40 [0x2811d60f5d428996,0x914286013a285705,0xeb42860512839607,0x9142860542899605,0x5eb28505c1428676,0x7569128605289950,0xe3d14286055c1286,0x1428dd5059d12850,0x1b5d28501491d850,0x100e28501ca2850,0xe1e142850149ed85,0x160e2850140fd85,0x52815d512e14285,0x14eed85052811d5,0x18fd2850150e285,0x69142850142813d6,0x512813d61428a95,0x5128e9605121a86,0x5569128505691286,0x1473d855128a9]
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 101 [0x73092a307bc09191,0x4d31711a11ac4d70,0xda0d11a1f1d190dd,0x1231717171aa0d90,0x3b1d3e4d1319e9d3,0x17315d05d1f4d319,0x7ccdb070753ab09,0xd3b1d42df9d171a1,0xde4d1c0db0d25df4,0x710c0ddceb25d705,0x1717b0d15d1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := decS s10_W 40 [0x4c1428601455d85,0x148b2d501428ad5,0x1475d85014d1285,0x756b123601c0d285,0x13a2399676b1235,0x7942399670142d96,0x23399967012aa360,0x79136707914d9605,0xa95691423996707a,0xd57142366d642399,0x60521a3996014233,0x21a341d67121a3a9,0xe9996751a1d23601,0xe96769123e960523,0x670523a4d605c123,0x55ceb2367569eb23,0x9239965691239960,0x98b6055c23996756,0x9505692399605239,0xd652399a95569239,0x5051233d57512366,0x1426dd]
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 71 [0x3923912127120171,0x5b35d3935d0a0c4d,0xd0d213938d13905b,0xdc0de0d2d0d7ab0d,0xd990d845d49d4de0,0x39139162da0d45d0,0x3913962d14d7d391,0x139d0d148d391e0d,0x153]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := decS s10_W 40 [0xdeb423604c423996,0x2360e3d4239960e3,0x60142eadb6017fd4,0x1423abd6014349db,0x23995014238ddb60,0x399504231bd50c0d,0x501a3d239960b5d2,0x1ca3c9501ca2a2d,0x791ca23606b1235,0xd1ca3501ca261d5,0xa2349601ca209500,0x5b23501ca349501c,0x350162d2a2d50e0d,0xde0d12360e0dd3d2,0x2360e0d6b1236024,0x60795b423605b13a,0x1e1423604c5b423,0x42d959605b420950,0xa359606b12339601,0x951420939596012a,0x6791423c9613a23c,0x23c9396142c939ba,0x5123c93961bb]
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 62 [0xd2121055d139e981,0x12175d5928128165,0xb2121285d1285d15,0x395d065d1895d08f,0x5d40d30d7a130d6a,0xb2a5d6bb5d06b20a,0xf0dc5d6]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := decS s10_W 40 [0x9395967a12339596,0x39556b123396142d,0x612aa3395966b123,0xb3c9596014c9ba59,0x59607914d959601b,0x6b123e9607a7913,0x377d49606b691236,0x596012b349596014,0x16fd2350190d349,0x3a2d9507913a2d96,0x13a2096012aa3501,0x2dd96013a2095190,0x601252dd95079125,0xcb792350cb79123,0xacb12360cb253d35,0x39a960cb12aa3607,0x607a12d9396cb123,0x2d939601e5d2d939,0x360512d939689d14,0x91e5d2d9607912aa,0xd9607912d9c7d607,0x60142d94964a0142,0x912d90a6057912d9,0x7a142d9607]
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 70 [0x2f0dd5d1b5dd5d6b,0xe5de5d055df0dc5d,0x290175d5901d01d,0xd502911d06029029,0x231d11d021d31d21,0xb8f5d080ad02f5d0,0x1d41d6c052941d05,0x506d20291ad0294,0x51d029029]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_13 : List (List Nat) := decS s10_W 40 [0xa12d9507a7912d96,0xd507912d950d607,0x142d927d6012d95,0xd9acd601430d2d96,0x7d501e5d2d950142,0x89d0142d96012d9c,0x50512d9505142d96,0x79142ea6012d90a,0x12350d64a07a1236,0x349607912b2364a0,0x601234950d607a12,0x69791236791423a9,0x4225d6579123a965,0x607a791225d60791,0x123a967a69d79123,0x3612aa339a967a79,0x12aa3e96012aa1a,0x9c2aa36012aa3a96,0xaa36012aa341d601,0x6121a339a9619012,0x2339e9610d512339,0xd396051209396691,0x1485d2096512387,0x14223d5]
set_option maxHeartbeats 0 in
theorem s10_l_5_13 : LevelN true s10_T 5 s10_d_5_13 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 76 [0x6d01d5b00d1c0290,0x1d5b95011d2926d1,0x1d02ad35352931d2,0x2935346d36d00c35,0x6d053ad2956d556d,0x6d36d51de7d20890,0x78d26d16d0290804,0xa4ad07b7ab966d0,0x76d6047b9b076d7b,0x166d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_14 : List (List Nat) := decS s10_W 40 [0x42397d601421a096,0x9e9601495d23601,0x9519691420960142,0x9614209a95691420,0x142349a966914234,0x42d4da96051422c6,0xde9610d0121a3601,0x5121a23d6012332,0x1a3a960521a3e6d6,0xa96051223d544d12,0x5121a096121a332d,0x1a3a960512397d60,0x96121a3b9a961912,0x19c21a36019c1a3a,0xd1a3a96019c1a350,0x610d5123e4d60163,0x33de9610d69123e9,0x651a1d2341d60512,0x1d23e960541e23e9,0xe9605195d236691a,0x1969123e96051209,0x913e9669123e9b96,0x606913e9d1d60bc6,0x22a096190520901d,0x51]
set_option maxHeartbeats 0 in
theorem s10_l_5_14 : LevelN true s10_T 5 s10_d_5_14 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 58 [0x9e90606061497949,0x6a86d22d1059a96a,0xa6d96da6d296d86d,0x61d261d2c4979731,0xa25ad9b88d9b3b9a,0x90d2daab6db6d7b7,0x4a49071d71d3ca94,0xea]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_15 : List (List Nat) := decS s10_W 40 [0x5209b95051209496,0x1209619569120960,0x605130d20960536d,0x520901d5051209fc,0x12096051209dcd60,0x9a95569120950569,0xd360522a3b965120,0x1265d34961901265,0x349a965691234960,0x1ab23605122c5512,0x236056923d6d6569,0xbc523d6d60bc5eb,0x19c2360123d1da96,0xa960512d4da96069,0x60512d4d50521e23,0x9490a60122a090a,0xa60130d2090a6012,0x12303d601209fc0,0x3d5012303d49619,0x3dd50122c0a50123,0x5029d142f7d60142,0x601422dd50142f7d,0x6d4236014b0d209,0x190]
set_option maxHeartbeats 0 in
theorem s10_l_5_15 : LevelN true s10_T 5 s10_d_5_15 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 91 [0xa0101010fac6d601,0xf6d81de6dd6d1918,0xad07d081d3490790,0x4c0608a103797ad6,0xc07d16108a71d68a,0x989a2c6d161661d5,0x2d917d17d15ec315,0xa16a127d027d6a2a,0x58908937d37d5349,0x491d369b91]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_16 : List (List Nat) := decS s10_W 40 [0x239cd6014242d096,0xd3601442d3496014,0xc1425dd6016d1458,0x960143f2d96d604,0xfb420949601b8d42,0x22a3dc604209dc50,0x9dc6190fb2b23604,0xd6042dc9ad504234,0x23dc6ad60423dcba,0x49601430d2a09604,0x420994d601430d09,0xc61901c8d2096190,0x409fc4960142a09f,0xb20960183d209501,0x60420949b9619012,0x12b2095012b20949,0xd09601290d094960,0x1420967d6014278,0x45d096014a5d2096,0x601430d205d60142,0x20994d601430d2fc,0xc4d601c8d2095014,0x39d1420960142fc,0xed20960142fc01d6,0x1420ed096014a]
set_option maxHeartbeats 0 in
theorem s10_l_5_16 : LevelN true s10_T 5 s10_d_5_16 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 41 [0x269ca47d590191d6,0xd57da1d1a1de947d,0x8bb9152db98ad057,0xd67d68ba1d06a98b,0x77d3d6d1977da991,0x81d19e6d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_17 : List (List Nat) := decS s10_W 29 [0x2ed09601488d2096,0xea6012b22a360142,0x60142380d601422a,0x14380d50142a380d,0x33cd601422a35d60,0xc6014a5d2a360142,0x423ec9960142eae,0x81dec6014281d496,0x950183d234960142,0x12b23cc60183d34,0x349cc6014380d496,0x60190d349cc6012b,0x2b23b96014239bd,0xd496190cb2349619,0x1445d3496014235,0x290d36012349f1d6,0x7d60cb1234960c01,0x1422c1]
set_option maxHeartbeats 0 in
theorem s10_l_5_17 : LevelN true s10_T 5 s10_d_5_17 := levelStep_fast (nl := 186) (nx := s10_x_4) (decH s10_P_5 39 [0xaad9add1d2b9f6d3,0x97d592ca287dd1d1,0xda7dbadca87d18d1,0x9e997db7da7d59b7,0x8959a9ca67d28b8,0x202]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (((((((((((((((((s10_d_5_0 ++ s10_d_5_1) ++ s10_d_5_2) ++ s10_d_5_3) ++ s10_d_5_4) ++ s10_d_5_5) ++ s10_d_5_6) ++ s10_d_5_7) ++ s10_d_5_8) ++ s10_d_5_9) ++ s10_d_5_10) ++ s10_d_5_11) ++ s10_d_5_12) ++ s10_d_5_13) ++ s10_d_5_14) ++ s10_d_5_15) ++ s10_d_5_16) ++ s10_d_5_17)
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) s10_l_5_2) s10_l_5_3) s10_l_5_4) s10_l_5_5) s10_l_5_6) s10_l_5_7) s10_l_5_8) s10_l_5_9) s10_l_5_10) s10_l_5_11) s10_l_5_12) s10_l_5_13) s10_l_5_14) s10_l_5_15) s10_l_5_16) s10_l_5_17)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 709 = s10_d_5.length := by decide +kernel
def s10_P_6 : List (List Nat) := [[1,0,2,3,4,5,7,6,9,10,20,16,21,11,13,17],[23,8,19,26,28,31,22,18,29,15,27,46,25,45,39,14],[40,34,43,36,38,49,47,33,51,30,41,50,65,76,54,64],[42,52,53,56,69,71,35,66,75,44,57,72,257,651,694,55],[67,83,91,334,619,80,86,251,252,255,315,327,328,417,37,48],[59,62,63,70,84,87,96,146,254,256,258,260,388,396,410,412],[686,687,744,746,61,74,85,92,97,98,133,176,241,248,249,250],[253,262,269,270,275,292,303,306,307,316,335,336,352,354,355,369],[373,374,378,430,432,470,511,561,608,610,677,734,798,808,860,869],[94,95,99,111,114,116,117,141,142,200,201,209,212,219,223,226],[227,233,242,246,259,261,263,264,266,267,268,272,273,274,277,278],[279,281,283,285,287,290,291,313,317,318,320,321,322,323,324,325],[326,329,330,350,351,366,368,370,371,372,375,379,380,382,383,384],[387,395,397,400,401,405,415,416,423,424,426,431,441,443,444,445],[446,447,449,455,459,460,461,462,463,464,465,471,472,493,495,500],[501,502,505,507,508,514,516,517,520,521,523,526,527,528,529,530],[532,541,543,551,553,562,563,566,567,573,599,604,605,607,609,611],[612,613,618,622,623,626,639,658,667,671,699,700,709,736,743,745],[750,752,753,763,765,768,769,777,778,791,792,796,797,818,819,823],[824,836,844,879,898,68,77,93,135,139,140,143,144,145,148,149],[150,151,171,174,180,182,183,184,189,197,198,199,202,204,205,206],[207,208,213,214,215,216,221,222,224,225,231,232,234,236,237,243],[265,276,280,282,284,286,288,289,293,294,296,297,298,299,300,302],[304,305,308,309,310,311,312,314,319,331,332,333,337,338,339,341],[343,348,353,356,357,358,359,360,361,362,363,364,365,376,377,381],[385,386,389,390,393,398,399,402,403,404,406,407,408,409,411,413],[414,418,419,420,421,422,427,428,429,433,440,442,448,450,451,452],[453,454,457,467,469,474,475,476,477,478,479,480,481,482,483,485],[486,487,490,491,492,494,496,498,499,503,504,506,509,510,512,513],[515,518,519,522,531,535,536,542,544,554,557,558,559,560,564,565],[568,569,570,571,574,575,582,583,588,589,591,592,593,594,595,596],[597,598,600,601,602,603,606,614,617,620,621,625,627,628,629,630],[631,632,633,637,638,641,644,645,646,647,649,650,652,653,654,655],[656,657,659,660,662,663,664,665,666,668,669,670,672,673,676,678],[679,680,681,684,685,689,690,692,693,695,696,697,698,701,703,705],[708,712,713,714,715,716,717,718,719,720,721,727,728,729,731,732],[733,735,737,738,747,749,751,755,757,760,761,762,764,766,772,774],[775,779,780,781,782,783,784,786,788,790,793,794,795,799,800,801],[802,803,805,806,807,811,812,813,814,825,826,830,835,837,838,839],[840,842,843,845,846,847,848,852,853,856,857,858,859,861,862,863],[864,865,866,867,868,872,874,880,881,883,884,886,887,889,890,891],[892,893,895,896,900,901,905,24,110,112,113,115,123,126,127,137],[138,147,172,173,175,177,178,179,181,185,186,187,188,190,191,203],[210,211,217,218,220,228,229,230,235,238,239,240,244,245,247,271],[295,301,340,342,344,345,346,349,367,391,392,394,425,434,435,436],[437,438,439,456,458,466,468,473,484,488,489,497,524,525,533,534],[537,538,539,540,545,546,547,548,549,550,552,555,556,572,576,577],[578,579,580,581,584,585,586,587,590,615,616,624,634,635,636,640],[642,643,648,661,674,675,682,683,688,691,702,704,706,707,710,711],[722,723,724,725,726,730,739,740,741,742,748,754,756,758,759,767],[770,771,773,776,785,787,789,804,809,810,815,816,817,820,821,822],[827,828,829,831,832,833,834,841,849,850,851,854,855,870,871,873],[875,876,877,878,882,885,888,894,897,899,902,903,904]]
def s10_d_6_0 : List (List Nat) := decS s10_W 40 [0xa429b601fa4230b7,0x2860c01fa423701f,0x701fa42399701fa4,0xe0142360791fa423,0x2d7190142302d7d1,0xa1e1423601423b90,0x4261d60e0e142360,0x97000d1fa43601fa,0xfa420961901fa420,0x4971901fa42a3701,0x1fa434961901fa43,0x4237190119d42370,0x706c1423397706c1,0x1423b971906c1423,0x36a9d06c1423706c,0x14230ad6a9d0142,0x1423706c1423fad7,0x634d1fb423634d06,0x4230bd634d14237b,0x31b7061b1d423701,0x82d1423601b1d42,0x1435a71b1d4237b6,0x5a64a014235a7706,0xc014235a701429b,0x143391b5a7]
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 344 [0xb2ea242ea2ea2626,0x242423b24242ea23,0x9239239242423924,0x1a21a23923923923,0x2424211a4100e1a2,0x920e210e99102020,0xba210eaba2ba9929,0x31026020219921ea,0xea141ea41ea1ea31,0x9730e197915d05d1,0x9791979660f19491,0x719110e193a19791,0x5d2c92eb24205d19,0x94690fd769c90fd1,0xe720e69c969c946,0x2592596c240e6923,0x70e360e2291750e3,0x1d9925d80e229231,0xa73daba1993da99c,0x925d3350f760f31b,0x9fdba3baab99ab9,0xbb040bb039fd860f,0xa3731363950f0690,0x312103031ba99dab,0xf73673631031612,0x64230606010103a5,0xe15b90e134335d2,0x60f13c0e5bb0e13a,0x43c0e35d199a60f9,0x1613131319919943,0x2d0eb60f45d31313,0x290e032493a24e0e,0x73b0e723b55d3249,0x55de0e269a0e]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := decS s10_W 40 [0x14285a67014285a7,0x235a7014235a9970,0xd60f0e1423607914,0xd1435a601425a61,0x2361901d5d423700,0x90142095a701d5d4,0x2a35a70142095a61,0x701423495a719014,0x3495a6190143495a,0x4bd6014233bd6014,0x6014ab235a701423,0xc3d23396701c3d23,0x1d5c1d014221d601,0xc1d0142339701422,0x337d7c1d014238a7,0x642371d6c1d0142,0x648c3396042371d5,0x423f4d601428c860,0x423604b142339701,0x6013a28c339704b1,0x14ced236013a28c3,0x614237061428960,0x43297063b14237da,0x56232967061]
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 344 [0x12102040e219b241,0xa31239239145d239,0x370e860e1a050e11,0x131313131691f0e8,0x1e13131313131313,0x991fd399c9991fd0,0x999c999c999c97c9,0x5d101e719399199c,0x49c60f19791975d6,0x9194917193a80e19,0x5d77919791979197,0x69269d60f2ebc926,0x69c969e1d75d3c97,0x9c969e1d725de60f,0x3b1d3c1d3c969c96,0xb1d3c1d3b1d73c1d,0x221e02411e101bb,0x2028229202020202,0x231e0285d0202028,0x728928949249f60f,0x251e8941e728985d,0x43731e2741e2785d,0x3070f24343434343,0x2432d242270f170f,0xe21b2491b242495d,0x261e02020202b921,0x8a5d470f2294370f,0x26570f282020232d,0xf921262412961e28,0xa20aa295df92151e,0x252d3242d320aa2a,0x403472d0fcec62d3,0x842d0934342d9342,0xb23a52d23200df0d,0x3c3200d01d3272d0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := decS s10_W 40 [0x3b92971906423297,0xb74a014232970642,0x7064329601423298,0x14231cd6061426a6,0x42f93770614f9370,0x4359606142864a01,0x230a770561237761,0x9960614239977061,0xb677c1423606423,0x4864a01423671423,0x5614370614857061,0x6130a6705613670,0x438a770614360d77,0x436706143db77061,0x43770643996706eb,0xb6767c14367067c1,0x67000d1436761430,0x72d14236061ca23,0xca35960614339597,0x59606162d3596061,0x672d1436072d143,0x56143597]
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 330 [0x934062d424211d40,0x3cfc12a90b5d8ec0,0x5d3221d4232d4242,0xd02026202182d32c,0x2dfa3e5dd5dc5d60,0x960d460df5d171e8,0xdf0d4045d47c0944,0x94216d06d40d5d21,0x3a06d4040404123,0x2d3216d1092d300d,0x43a2d92d043410a,0x43434041a404a0d4,0xf709040a0d04043,0x970969710940967,0x446d36d0426d07c0,0x9457c81e50b2d40,0x576d7c66d56d0905,0xbf0d86d07c91e47c,0xa6c56d4a1e0521d1,0xd66d009b1e096d3,0xea6d0090300906c0,0x90276d0096c06cc1,0xa86d2391e0090300,0x936d0091b6d26da,0x3a040404b6d0150f,0xed1ea0d0446d0a0d,0x434343434e1e3a1,0x1010101b2d01404,0x32c6d3210323032,0xc2d2d6de5d103232,0x20302020f1e30230,0x32030f1e20202e0,0xe207b12e770f37b3,0x22]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := decS s10_W 40 [0x6130a59605613596,0xa597031d61435970,0x61438b597061438,0x679142370613a236,0x6123397067942360,0x90b706123390a705,0x61423390b6014233,0x706143e9606141a3,0xa051423719056423,0x6142370514230b74,0x1a36061423a97069,0xe96056123e970561,0x2361905623605613,0x364a0561237057c1,0xb7051230b64a0512,0x7051238b60561238,0x56123a9705696123,0x230a64a061230a70,0x8b701230a0b64a01,0x1d7c14237061230a,0x237031d14230b703,0x614231ad7071e614,0xf1e06142370]
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 366 [0x23ca042e32e3ca3,0xf12e020203052e2,0x3c2d262ee1e6c287,0xdd9d6d495df94e4d,0xde2d882e72e412d2,0x8492eafd3842d9f2,0x414afdb2ea2ec2d4,0x2e38c2ed9803e2d0,0x7f5d323103f2d02d,0x32343437da72e129,0x2a42a42a2d93230,0xe6d42ad92b42b42a,0xd690abe2e2c92c92,0xda69069ab003d10,0x3a1696d343ada169,0x2b03a003d132b12b,0xd930d939a3106103,0xb30b07dd93d93f6d,0x3d9f2e2a301d2a0,0xdd932a17dd901d2a,0x17df6d47d37d8927,0x1350d77d67d57d30,0x97d87d130d20d313,0x139a303e19a1890b,0x813e16a6913130d3,0x923e00908392d80,0x6906a13dac0ab08,0x2d0da30ca01063ca,0x161810133c80bd9e,0x333e3a23d13c816a,0xb187d3a0ba6d27d,0x30b00b3013d1613,0x43e23d066a97d07d,0x3e009ab0ab83a2d8,0x3ca0970fda08095,0xf3f2d02bd2d30da,0x12b69a70f3463e45,0xda0140d904041404,0x10340d9]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := decS s10_W 40 [0x2360d7061afd4237,0x142360d8b74a014,0x4b0d36061423c2d7,0x4237061442d36061,0x36016d14236064c1,0xa014238a70143fd2,0x42097014238a0b74,0xa370614209619061,0x706142a361906142,0x6143496190614349,0x142361906423b970,0x2371914230b6197c,0x609a142361909a14,0x61443d360614ab3,0x423b90b605b14236,0x4230b60614251d61,0x42364a07c1423701,0xea6014251d54a7c1,0xa64a14230b606142,0x960142ea54a0142e,0x74a0143496014234,0x4239964a01423d2d,0x4a042399601]
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 324 [0xf73e134335d16434,0xd70fc70f4b70f550,0x91d90d9019a02b69,0x6cd924d949a4f4dd,0x43132d9323243212,0x94b50f3d9c9d93d9,0x93b4d347ab4a9abd,0x83edad93da73d93d,0x7da7d9a169e70f71,0x5143d093e33d37db,0x89e6d011d896b1fa,0x3d11d8919119147d,0x53d57d47ba7d1013,0x3053d3267d320320,0x69484848077d8b7d,0x93e10153d33d3048,0x20d143d0309a0813,0x9a3e009130d31310,0x2602020203020400,0x3163ed1e35153030,0xa47ca17671ca1b3e,0x43d3e01c3eb3efac,0x503e131e3e434343,0xd1d43e13e0404094,0xb4d040c3eb5d73e4,0x45f3e0d1d0409040,0x5d0e449090549509,0x23ee2e54071eb5d4,0x694883e049553e49,0xb4d4874869418146,0xe704eeedf3e104e0,0x10d406901040914,0x14e409aac]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := decS s10_W 40 [0x238b0b706193d236,0x30b714238b0b6014,0x193d230b60193d42,0x3d236015fd230b60,0x4236014ab236061a,0x896da01428960791,0x670148929603b142,0x1428929705128929,0xd6014289b9297190,0x42894dd601428976,0x2896014289c9d601,0x8960142893967014,0x90a5051289505142,0x8a61c01428960128,0x6190142896014289,0x14218d5014289b9,0x3b1423705123a6d6,0x297da05123297da0,0x423b929719da1423,0x3970142399297da1,0xda0514237da01423,0xa01230a6da051236,0x37bd7da014238a7d,0xda0142]
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 341 [0x4e03d9303d932fd3,0x430da34e124ed3e2,0x3da32fd3da343e3e,0x50f3736da3c50f37,0x4a9d2dd962e4f94d,0xf10101c7d0134e41,0x63d1818484d7df70,0xdec308df7de7d216,0xe44e18d83d83d273,0xd238d28dfc93d354,0x8d58d48d64e83d42,0x274e8a52d329a236,0xd3268d84e318de7d,0x93dec328df7d9a78,0x62d1fc73d94e231d,0xa2578d3a4e38d08d,0x25252180f080f529,0x25280f2521b2b4e5,0xa5d88d2525252525,0xdec398d41d41d42d,0x93d3d4ec4e41d273,0xa28a28aa8d41d2fc,0x9f4e8ae4eb8d8928,0x2d8925252525b4e8,0x89a8d98d205e8a25,0x9289225e8a15ec8d,0xa235e8a9a8a28a28,0x1d528a28a29a45e8,0x8955eec21252d7d5,0x2561d61d898a28a2,0xd8961d28afc65e25,0x5e13161dc8db8d62,0x16a8a30d375e19a7,0x1372de7d092d8d02,0x931f7d40de8d093,0x9473d094e8d3108d,0x10d8a027285e40d0,0x272d0908a01095e,0x208a01a5eac0201,0x727202]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := decS s10_W 40 [0x1423b9619da14236,0x123cc6014281d5da,0x143297da01423605,0x97053b123297703b,0x1232960f0d3b1232,0x9707914232970f0d,0x23b9297193b14232,0x4236053b12363b14,0x97704b14237193b1,0x7014282967014282,0x5123297701433929,0x3296704b14329770,0x296704b143604b14,0x3297014829570148,0x2967051329670514,0x701438a29770130a,0x32959670143db297,0x9701423f4d397051,0x3a23296013a23392,0x9296051233929701,0x705423b92970143e,0x2329a97069142329,0x9605f3d123297014,0x511a32]
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 349 [0x20b5e20230202020,0x202026a260b5e29a,0xd8f8dc5e283d1020,0xfa909d3c3803018,0xe21f8d2d8d44e138,0xdf921d8d2a92d954,0x31d493d819da92f8,0x3038d13028d82a98,0xa16181813180109d,0x8d318183e5ed5e16,0x8d9b2592424f5e28,0x5d521ba3d242f5e8,0x1df0d251b210242a,0xd41d1229da3d0202,0xd29d898d09a3d2b3,0xd464e74d40d09000,0x232d8480f06e248,0xf82680f858d580f2,0xe980f880f074d780,0x6e0448d1b074d16,0x258d51b239d0201b,0xe2c5e0260d21df0d,0x9d59d49d21b52526,0x89d9a249d79d0256,0x908000d68d0936e0,0x46e99d0090259d00,0xe79d269d02020202,0x266e56e029a39d16,0x4e176e476e202020,0xd2a9d4e2e4d2b3dc,0xa92b3df92185e2e4,0x6ea93c80a8d8019d,0xda922a022a280d28,0x16e4e1a9d21b8d10,0x89d296e95e12a80f,0x4ee92e902b80f09a,0xb74e2aa9d01061f,0x20a932a932a922a2,0xc9da9b9d3]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := decS s10_W 40 [0x3e929605123e9297,0x32970523b9296051,0x512329a97056912,0x3dbd601423c2d297,0x97014b0d32960142,0x791423704c14232,0x2961901420929719,0x90142a3297014209,0x4929701423492971,0x7014349296190143,0xb23297190423b929,0x9b6014ab3296014a,0x96701429b60142f9,0x1429b39601429b5,0x429b8a61c01429b6,0xd23601d0d2f93601,0x601d0d23596701d0,0x142f93701d0d2339,0x2339770c142360c0,0x970c14233960c014,0x14238a70c014234,0x2360c014238bd70c,0x601421b6a671498d,0x4231b996014281b]
set_option maxHeartbeats 0 in
theorem s10_l_6_7 : LevelN true s10_T 6 s10_d_6_7 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 381 [0xea22a01d205e2aea,0x2aa9201d84e2a80d,0xa9e9dd9d2aa92a02,0xc8d78d893cac040d,0x3cf9d08909d0e8d1,0x1ad0ad0d9db9d892,0x5e1612c80f115e3a,0xad23a99de9d2a6ea,0xbb25ee92020d80f0,0x5e1a91adc9dd5e06,0xa92a94a92a920a93,0x9212f4d280d2f4d2,0xa9c9a945eaa2a92e,0x3d51daaa9b6e2a94,0xe5e051dfa101991c,0x80f13ad2ad2c3d01,0x1191d7d531d6bfae,0x908911d51018911d,0x42a955e80822ad08,0x8046994e8083ad30,0x931061d10d6ec6e,0xa4e09f9d4e6e865e,0x6d27b2f6e0090408,0x97b2027b2427bc,0xca03b02040409c7d,0xb480202ca2cc07e2,0x2427e848cc2417e3,0xbcce9049804855d4,0x3baa03b03b040203,0xaacc3bcc3baa3b24,0x4325a37e2e92cc3b,0x5904040947e00920,0x2020c626257e0090,0x4248f80f29429480,0x7e0e904040767e80,0x4fb87e8348473fb7,0xc6d520407173a743,0xf5252167e537e252,0x47e39560d4c7d090,0x57e1a405405b925]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := decS s10_W 40 [0x3a231b601ca231b6,0x37cd60794231b601,0x6a609a1426a60142,0x512f96a6014212d,0x6a86d601426a47d6,0x26a6701426a60142,0x6a0a505126a50514,0x6a601426a20d6012,0x601426a7b6190142,0x51f9359609a14359,0xa14237059a2f9360,0x14237709a1436709,0x1236059a4236059a,0x230a6059a235059a,0x3709a42320d609a1,0x8d2f9360b1e9a142,0x396052f9312d601e,0x670142f987512f93,0x701423c970142f98,0x512f93701423c96,0x93997197142f9377,0xc967142f9860142f,0x71423]
set_option maxHeartbeats 0 in
theorem s10_l_6_8 : LevelN true s10_T 6 s10_d_6_8 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 383 [0x902026202007e202,0x7ef91f96417ef91f,0x190f427e8f94f917,0x45baab7ea7e897e1,0xfb5baafb5bfbaa5b,0x313c7e1314ad3131,0x4d5ad4ad31e915ad,0x3290f1313131d7e8,0x525252152e7e3131,0xd12c5d7ad6ad1f7e,0x513152108e82d38a,0x4d3151f7e51e7e31,0xd139ad138ad118e8,0xed13131ced128e84,0x8e82d3badaad131c,0x1348e13131319ad3,0x650f101d3d01013,0xd3d34ad1dc1d3d01,0x268e13158e4b1e9,0xd0101dad078e3cad,0x1214b14b14b101ea,0x20d13037b314b14b,0x8e4b3dc17b14b313,0xa31d3d3eadcaddc8,0x3198e4b1320d14b6,0x14b14b1dc13131dc,0xd3131315a3c7e1e9,0xfad3fd35ad1e9130,0xd9b10bd3131dc131,0xd159b19b17a8e16a,0x1bd12d5d1568e27a,0xf317a8e171596ad,0x2bd016490f7ad139,0xbd121210e5d21dad,0xd11bd8ad1c134bd3,0xdf40f5bd313bd0ca,0xa0d3dad0344bd16b,0x8e42425bd078e08e,0x42690f4590f27bdb,0xd8e432c8e42b8e]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_9 : List (List Nat) := decS s10_W 40 [0x77512f9361423c95,0x14f9867142f9399,0x143c9570143c967,0x142370d67051f936,0x9370d705123ed360,0x970512370d60512f,0x512f9370512f93e,0xd2360512f93a9719,0x190142f9097014de,0x42322d70142f9096,0x4970142322d61901,0x1485d2360142f93,0x3d428701c0d2f936,0x87701428f6d7701b,0x142811d770f5d142,0x1483967142859670,0x5142870142839670,0x1280a6705128670,0x142867014288a77,0x8db6701428db799d,0x428601eb42860142,0x9960142892d64a01,0x1428]
set_option maxHeartbeats 0 in
theorem s10_l_6_9 : LevelN true s10_T 6 s10_d_6_9 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 348 [0xf990f3890f790f2,0xdc8ee8e7bd8bd2a9,0x1019bdd8e9bd318b,0x90f1b90f01f8e010,0xf10101f8e01010c,0x10a0ff90f0e90fd9,0x1abd01ead010abd,0xf1e915a25a15a21,0xd1315a1e9316a31a,0x1fad58ed7ed0d13f,0x6ae9fad363d0d0bd,0xa610bde8e3d0d161,0x1bbd9ad8388e18e2,0x98e28e050f29820d,0xe1aadb0d31312910,0x17bad15b0d1b0d09,0x99aadbbd6bd1543d,0x878bad2a0f09e171,0xe1d15a718163a0f1,0x48e1e9131314738e,0x39b939b9131315a3,0x29e09019e5092714,0x19b010102029b02,0x9e1b939e1419b101,0x390b9e3d1a3d4104,0x3969e059edbdcbd,0xd0b9e3d7bd00929e,0xb903989e79efbdeb,0x404172010201b90,0x939b939b93971039,0x9b939b939099e39b,0x39139d26db939b93,0xb02b2d0450b939b9,0x902a9e03936d0401,0x7c04009ebdcbd0b,0x9e390cd44a0f5039,0x401b209b0575b95b,0xbd46d0419e039020,0xfbdd]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_10 : List (List Nat) := decS s10_W 40 [0x1428ebd601428596,0x28f6d601b3d42860,0x42860142815d6014,0xd60142811d60f5d1,0x1428b9d601428cc,0xa50512850514286,0x2860142820d60128,0x286014288a61c014,0x7b61901428601fb4,0x23601428b9601428,0x96714339596701ca,0x377013a236751235,0x7051233977079142,0x7914360142339997,0xeb42377051339670,0x3997051423997705,0x2360542399670542,0x23771423a9676914,0xd605c14236705c14,0x705121a370142341,0x5eb236705123e97,7]
set_option maxHeartbeats 0 in
theorem s10_l_6_10 : LevelN true s10_T 6 s10_d_6_10 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 552 [0x1020202b9c9e29b2,0x1512151b95a0f145,0x6e81e49394939495,0x9394939493949392,0x496a0f4493949394,0x54921497a0f75491,0x99a0f4951b58a0f4,0x490509c0daa0f05b,0x93959c59c59cd9e5,0x549509459c59c54,0xf4e9e54950509509,0x95ca0f395c0d5ba0,0xa0f2125050905b94,0x49b9395252752b9d,0xd56db939b9ea0f39,0x39b939b939439249,0xe039f9e139b939b9,0xe9ed9e51c51c390a,0xd06d51c51cfa0f39,0x2ae391ae59d29d66,0x3ae05b9e3d01c1bd,0x2db91cb9395ae4ae,0x6d512d512d512d51,0x5010b91569d276d1,0x501c3907ae206ae4,0x1010101039101039,0x39108ae121b92c0d,0xd513979d86d1391,0x9ae12b2d141cd5c,0x8905090101b9aae1,0xd450390204020090,0xed5cae395bae250c,0x1010175ded575b9d,0x202c9e020101010,0xcd2cd20404040202,0x39e41020202d0d03,0xdae4f915941b3d41,0xd81590449e14cd41,0x801e3d35cd5980f3,0xf3d4adae0304304d,0x1017cd06cd104d0,0x8ce9cbd010101d0d,0x4a00a04a010d0a0,0xacbdbde94a8cd04a,0xa1a4a1a4acb01a04,0x1a41a4a1a4acb1a4,0x59e1eae01a4a1a4a,0x591289d96d159f9e,0x200b0f8cd03d1591,0x59fed0ae04fd590,0xf1d69eeae0fed01,0xeb1e8c59f1d59059,0xc598c598c5915936,0xd0e0d0590598c08,0x40101060a401b0fe,0x299cdfae32921ae0,0xe2a2ae60610be0bc,0xebd00906bcdacd1b,0xd2beac2b0f080309,0xacc]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_11 : List (List Nat) := decS s10_W 40 [0x7052399605123996,0x7056912370523995,0x75123a9675691236,0x55c12367055c1237,0x3990a60512341d60,0x5d36701473d36012,0x3632e01423670145,0x42320d99601efd42,0x38a997704c142370,0x237701427dd60142,0x1eb423db770e3d14,0xb92d74a01423db70,0x1423db99701423d,0x143b2d67014261d6,0x32bd67014d123670,0x2a36701420960142,0x3996701434967014,0x36701491d3619042,0x701c0d236701475d,0xd0e42360423997b6,0xb42367059d123601,0x38d670142ea64a0e,0x70142]
set_option maxHeartbeats 0 in
theorem s10_l_6_11 : LevelN true s10_T 6 s10_d_6_11 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 398 [0xd92d0900a04a0109,0xe904a0cb3be04a40,0xe04d09bdcbfbd0cb,0xbe040dcb01a5be4b,0xafaecb06a01a04a6,0x7be04d0cb5bd1be1,0xbe3a13ae1a9be8be,0xa6d4ae79e250f067,0x13d2be1acd59399d,0x93b0f608be4be3be,0x4fd0590590305905,0xe059029599cd5ae0,0xccd4a0f1d89e599b,0xec1ef1d0590595be,0xe9ccd0bcd5915946,0xe0d05905908c06a,0xe906a02904b0fe0d,0x59059bc0e0d0590,0xe009a2d0109ac04a,0xe0200900a009046a,0x4095b0f70902027a,0xa01097090a7109,0x918ae0cb1a041a09,0xe0201a20abeaa015,0xe0b9040401b91aab,0x4adcdbbe05902d99,0xab6d1bbe00a104a0,0xf02dcbe6b0f0a10,0xa0adbe02d8b0f77b,0x1011cd011adcd04,0x101019ae01010101,0x1cd101010101aae0,0xd06b06b089089090,0x402020201901016b,0x40e9069002d4040,0x70974090cd70901a,0xcae70902bae02709,0xebe709590917309,0x101850f0ebe1a04,0x9080309a9e009016,0x9c09cfbe00a0405,0xd709cbe0d1d0404,0xdbe7e50f0947409c,0x709]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_12 : List (List Nat) := decS s10_W 40 [0x39992d6701b5d236,0xad701423998b7042,0x5b1ca23601423993,0x3959601d3dca2360,0x6024d12359601ca3,0x123dad501ca2339,0x1ca23601fbca236,0x23b9601ca237b619,0x3605b162d23601ca,0xd12359601d3d62d2,0x23705b14233970e0,0xa6055b1236055b14,0x4d5b1423705b1230,0xcad6024d5b123602,0x5b14238a705b123,0xb4237b61905b4236,0x35960142a2d59605,0x7013a23596051e12,0x2339597079142359,0x9619142339597051,0x3a23395961423c93,0x9596791423395971,0x960143c959651233,0x513395960791435]
set_option maxHeartbeats 0 in
theorem s10_l_6_12 : LevelN true s10_T 6 s10_d_6_12 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 361 [0x9590947409b9e709,0xce1a4fbe00ce70,0x16be43f3d4a9b0f3,0x2602021a8cd0dcd,0x26020202021ce02,0x4c602010102ce102,0x1212921212020202,0x10262292102103ce,0x12616125ce34ce12,0x203bfd6ce0bfd012,0x322d00a028ce7ce0,0x101722d722d222d6,0x202602ecd0201010,0xce024c0202029ce0,0xe26ab0faceecd02a,0xce020202e0204cbc,0x32292312bd3dce2c,0x206023ca020a20a2,0xf50f020202602020,0x2602ecd02020230,0xd0cfd10a01fceece,0xa373ca0cfd0203fc,0x20202ca9ce1ce2c,0x126120202024c626,0xe1612d6d12f9cce2,0xd10de802bd8dce3c,0xde61de293bd160c2,0xe141310dd44bd032,0xb0f1bb0f34de123d,0x114d2123de125dec,0xd5de214d16de04de,0x29de14d08de7de8b,0xeb0f1db0f02ce101,0xbd101bde0ade1010,0x10a]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_13 : List (List Nat) := decS s10_W 40 [0x5123d9d606b14236,0x23596056b1235970,0x1235056b123606b1,0x59705123e959706b,0x60123c6d50569123,0x473d3596014235bd,0xd59604c142359701,0xd143596014261,0x209596014d123596,0x5960142349597014,0x1491d3596014349,0x13a23601c0d23596,0x396013a253d36079,0x360123f1d507a123,0x13a237b619013a2,0xd52d360791252d36,0x970cb12339601253,0x42d9396079142d93,0x3397057912339701,0x79142d9607a7912,0xa079142370142d95,0x1423707914234974,0x30a6057912360579,0x7912]
set_option maxHeartbeats 0 in
theorem s10_l_6_13 : LevelN true s10_T 6 s10_d_6_13 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 418 [0x26262626262622e2,0x606202024c602606,0xd02023cd026022cd,0xd71d626256e32e5f,0x81d60626a07de2c,0x71d3666e42e35fd6,0x36abce8de1de3cd0,0x1d5971d5a681d032,0x20262020152e2628,0xceaaece160262320,0x10104ce1016aa0f,0xa010161010105ce1,0x79106ce19010890f,0x7cef5d0dd089fcd0,0xe08ce69fb0f726c9,0x63ca37373caddecd,0xeede1373730c0f63,0x91db1db1424f94fd,0x1591f914161f924f,0x4d12915c291f963d,0xe119dd2df9161291,0x91f919942421ee0e,0xf91f91f9161f924f,0x1db2dd1dd3ee2ee1,0x4ee8b15c8b142424,0x2dd1dd1e40f14124,0xc5ee161c0f14ee8b,0xeede6cd2c0f12125,0xe4cd18a4d16ee82e,0xf3c0f181a4d3eefd,0xd63d0107ee6de4c0,0xee3ddf97cd17ee3d,0x2e1a4d6c0f5c0f16,0xcd9ee31d8ee897e9,0xeecee1beeaeeade6,0x51d1fe0fefeeeeed,0xc0f498c0f7c0f518,0xe00e1bc0f5ac0f9,0xe0de4cd131d82e5f,0xe1551d154fe3fe2f,0xe5fe4dbcc0feed8e,0x9ee84817fe3f3d6f,0xa10a12fe8fe24d84,0xe2d3feaee84dd10,0xe181db0adb6a1808,0x4febee1db18afe9f,0x1808f2d]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_14 : List (List Nat) := decS s10_W 40 [0x79123607a7914237,0x7d707912350d607a,0x90e2339607914232,0x339a960142aa3601,0x339705123e4d6142,0x6012aa33960512aa,0x97012aa350512aa3,0x12339e9705121a33,0x3396190512339705,0x60512339a9756912,0x123a7d5512339a9,0x485d237014238cd6,0x6190142093971901,0xc0d2339601420939,0x21a3744d01423601,0x701421a3b9719014,0x1423610d01423e9,0x97014a1d23e9710d,0x423e9b971901423e,0x2096190514209701,0x2360514234970514,0x7191423a96196914,0x423b9a960514ab23,0xbc142361]
set_option maxHeartbeats 0 in
theorem s10_l_6_14 : LevelN true s10_T 6 s10_d_6_14 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 401 [0xdb4dd10adc0f1cee,0xa7ea2eec0feeedee,0xbde7cd24da95fef9,0xdd0d0ffc0f1f9991,0xb2e0fefee1db2dd1,0xfe63d18fe6fe2b7e,0x1815c291291010a1,0x2912912972912913,0x17129215a1291291,0x8b6a1591294dd129,0xd12912912915c291,0xdd18b3dd5cd1295d,0x16a0290296fd9de5,0xfda1d2916dd91d29,0xe8b291d0fbfe91d6,0xc2e8b1a1d2916a5e,0x18bcfe2de5cd186e,0xfe2907dd29391d59,0xcfe9918dd6dd291d,0x2912919fe5919dd3,0xa1d5a2918dd29131,0xfe0dfd132d0f5a10,0x97dddfd5dd2923da,0x918081f9d2e21612,0xfe790ee171efe812,0x3d1791ee17152c1e,0x29179dd0dd12c15c,0xf0229131816a291,0xc9e92ffe0202023d,0xb026310264d0fc92,0x1406fbc4d6fb14f,0x2a5a2b45a0fb0606,0x2b2a000f5d0fc92b,0x1190791062b01016,0x979197919790100f,0x9e6d791979119518,0x891989000f19ffe8,0x1989197919791979,0xadd019200f119189,0xfc969269269219,0x199200f100f1bdd3,0x1aa199199300f03d,0x997aadd0e97a0aa,0xd10a01400f07abdd,0xba101010100a0210,0x48b159196e41a9d0,0x12]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_15 : List (List Nat) := decS s10_W 40 [0x49c2360149c23a97,0xe96014263d3a9701,0x4d05121a370121a3,0xa332d744d0512364,0x370512332d605121,0x121a3b971905121a,0x23e970121a3a9605,0x5123e9e4d705f3d1,0x123610d05123e970,0x5123e941d710d05,0x1d236051a1d23e97,0x971905123e97051a,0x69123e9605123e9b,0x5120951905120960,0x22a361905122a370,0x4961905123497051,0x37190523b9605123,0x9569123619056912,0x6d1237195123a961,0xd36051ab23619053,0x6569123b96051243,0xc56912375123b9a9,0x23d1d70bc512360b,0x5123d1d605691]
set_option maxHeartbeats 0 in
theorem s10_l_6_15 : LevelN true s10_T 6 s10_d_6_15 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 473 [0x47fd29bb7bb2927,0xbb29424240bb4bb4,0x26715a6d0f15a729,0x3127d0fddd3bccdd,0xefd0bc6500f8d0f,0x905901020efd9d0f,0xf3ddd91d605910e,0x2913150d12910160,0x29131ddd2915c291,0x50d39a50d9a700f1,0x631026eddf6dad0f,0xc91da1dfddb9d102,0xca00f900f800fbc5,0xf16a68fd62b00fb,0xd9cdc9d07d600f50,0xaf2e22afddedd7d,0xcdd1c00f6dd5922a,0xd0671dd00f10c00f,0x60603dfe06cdd0c4,0xfc4d29064c06060,0xf0bcbcd2a0c29bd,0xf632acd0fe00f1e0,0x9150d10be65a1f00,0xf00c7a2a5a15a1e,0xc0ed17d2a010fdd,0x1edd9d0162b01016,0xd00f304c81d71d16,0x3e9d27d060ff00f0,0xc8ddacd210f110f,0x7de9310f061ed0ed,0xf34d0793ed2ed03,0xf610f5019510f41,0x9ed0f195810f8971,0xbd010f19700f47d8,0xf34d8979899dd0b,0xd19b10f019a10f91,0x244d057d820d7b2e,0x67d321020ceb30d3,0xfd0f991044d320eb,0x4d0c808077d83ed3,0x806982820e0f6692,0xe90101d10fc10fc9,0x910f010144d34d01,0x7da10f410f3a0aa1,0x13ac10f13d0ed998,0xe90990199aab1d0,0x10f099edd97db10f,0x13a13a510f99099d,0xcf9d0109e10f0090,0x2602f10f0100a02a,0x1ba13af10f12020c,0xba13a11edba0ad3a,0xade90ba23d0e9ba0,0x3a110f1ba0bafdd1,0xe33e160f59061e0f,0x2e90b2e0fe9159a6,0x10f181d592593e0f,0x262024c626324ed2,0x4ed61263]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_16 : List (List Nat) := decS s10_W 40 [0x23a960536d691237,0x360519c23a970691,0x51263d3a970519c2,0x2090a6051263d360,0x30a7012090a51901,0x123490a7190122a,0x230a60123490a619,0x23601423e9d601ab,0xd01424ed3722e014,0xd656d0142357d756,0x1c0e42360142357,0x9d14236031e14236,0x234971c014209602,0x1c01491d2371c014,0xdbed2370148ed236,0x14b0d23b6d7014b0,0xb0d23701423b6d60,0x14b0d237b719014,0x4242d37006d14236,0x704c14258d371901,0x2396d7016d4c1423,0x4c1423f2d704c14,0xb8d423701423f2d6,0x6190142098a71901,0x423498a70142098a,1]
set_option maxHeartbeats 0 in
theorem s10_l_6_16 : LevelN true s10_T 6 s10_d_6_16 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 323 [0xed16105ed13a03a1,0xd0800f5ed3010104,0xf29900f07fd29a1,0x925c29bfe020b0a0,0x4e0f8fd0295edbb2,0xe920b00f29105e0f,0x25a2e9320b36e0f2,0xed1790792025a321,0x20f497989797ed06,0x26ed8910189120f0,0xc9087ed37a7e0f08,0x10818089e0f8e0f,0x167671ca01220f01,0x37a6740202ca47ca,0xe0f0187418146487,0xfbe0f131310101a,0x91a91a91a904a9ce,0x6911911911911911,0xf010a10a1691691,0x42a94240101041de,0x14a92a9260f48ba9,0x42421320f4aa9412,0x2d92d93232624242,0x8ed99420f1738ed,0xd199620f3520f03,0x20f280d2720f47a8,0x750fa97ad9abd947,0x9820f2d97aa9ee0f,0xc95b820f42c95b2a,0x5b4c945bc94360f4,0x1920fc95bb6e4272,0x20f1492c17920f17,0x11911910179420f3,0x9169620f4520f119,6]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_17 : List (List Nat) := decS s10_W 40 [0xd143601491d238a7,0xd1436bd6091e00,0x22a37190fb420960,0x90fb423497190fb4,0x423dc5190423dc61,0x971901420905d70,0x209c4d71901430d2,0x19014209fc719014,0x7d7190109d42097,0x420901d719014209,0x61901422a0971901,0xa014209601422a09,0x209497014209cc64,0x9601420949619014,0x14209ec754d01420,0x9b96014209ec6190,0x6014209b96190420,0x30d209601420905d,0xfc6014209c4d6014,0x109d42096014209,0x901d601420907d6,0x3701422a34970142,0xa0142a364a01422a,0x3ec754d01422a374,0x90422a3b9701422a,0x1422a3b971]
set_option maxHeartbeats 0 in
theorem s10_l_6_17 : LevelN true s10_T 6 s10_d_6_17 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 337 [0xea14141ea10a3434,0x20f019ed01313131,0x20f9ed1c20fb20fa,0xf0b20f1a20f010d,0xf00f0ffe0f101d2,0xe20ffa270d2c711f,0x93f0ffa72f0ff20f,0x30f030f22c7890d7,0x10fe911979197911,0x20f90d590d770d23,0x5143d511917030fe,0x72ada7d65d05d171,0x9070d6b06b6ed2ed,0xf19090d0fa01907,0xd79330ffcd079023,0x30f17570d54d7890,0xd5791630f530f194,0xd130ff20f17151c3,0xd3ed73adb7d75d15,0x30f1979154d9ed7e,0x1add7171979830f7,0x930f197919791917,0x197919791979a30f,0x179197919791979,0x10101010154d089,0x56b534d01033d101,0x492b30f52c589549,0x9fa64d6b64db30f5,0xfa74f0ffa4919490,0xf495fa5020f610f,0x570dc30f5175795f,0x6b491949fa64d549,0xc30f64d496b76f0f,0x49120f710fd30f6b,0x4919491949194919,0x4919491949194919,0xf5491758f0f7f0f,0xd30f5e9151af0f9f,0xe30f72aed7810f51,0xeb040fbf0f0f30f2,0x7acf0feb7a2140f0,0x3eb7aeb2240f7aeb,0x44d53d101037]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_18 : List (List Nat) := decS s10_W 28 [0x1423ec7190142ea6,0x23619014281d64a0,0x142349cc7190183d,0x3eccc7014349cc60,0x619012b234970142,0x290d349719012b23,0x754d014234971901,0x2349b970142349ec,0x970142349b971904,0x12b23496012b4234,0x235d601290d34960,0x19014278d3719014,0x5d237190142367d7,0x9014245d3719014a,0x422cb960142fbd51,0x422c5014ab22c601,0xb96014ab2317d701,0x180e23]
set_option maxHeartbeats 0 in
theorem s10_l_6_18 : LevelN true s10_T 6 s10_d_6_18 := levelStep_fast (nl := 709) (nx := s10_x_5) (decH s10_P_6 242 [0x1d040e30f0902c05,0xf7b0d340f2340f0d,0x440f020202c05df0,0xfd230f0ffd540f02,0xa02740f640f0203f,0x40f440fe1df30f00,0x40fef0f02840fc96,0xa40f940f0740f690,0xd7a0a540fb0dff0f,0x4d940f494d430fae,0x40f4aed530f330f9,0xabedc20ff9991998,0xd4d630f299f9bedb,0xf27a69a40f4001f,0x7a697abdd69d4db4,0x1bed8697a69c40f4,0x4694c941ba01054d,0x87e4f97fe4c9494d,0xf24dcdec6e46945a,0x1f2146c94d4d101,0xded6e4301fc94142,0x79b40f0140f179d,0x30f2c9997472730f,0xf930f99c97460f8,0x9a30f247a4240f56,0x99c40f27a77a8ed9,0x101010101892892,0x549145d40f010101,0x6ee6ea3e4011e410,0x220fe10f400f101f,0x10101014d40f1010,0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := ((((((((((((((((((s10_d_6_0 ++ s10_d_6_1) ++ s10_d_6_2) ++ s10_d_6_3) ++ s10_d_6_4) ++ s10_d_6_5) ++ s10_d_6_6) ++ s10_d_6_7) ++ s10_d_6_8) ++ s10_d_6_9) ++ s10_d_6_10) ++ s10_d_6_11) ++ s10_d_6_12) ++ s10_d_6_13) ++ s10_d_6_14) ++ s10_d_6_15) ++ s10_d_6_16) ++ s10_d_6_17) ++ s10_d_6_18)
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 s10_l_6_1) s10_l_6_2) s10_l_6_3) s10_l_6_4) s10_l_6_5) s10_l_6_6) s10_l_6_7) s10_l_6_8) s10_l_6_9) s10_l_6_10) s10_l_6_11) s10_l_6_12) s10_l_6_13) s10_l_6_14) s10_l_6_15) s10_l_6_16) s10_l_6_17) s10_l_6_18)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 748 = s10_d_6.length := by decide +kernel
def s10_P_7 : List (List Nat) := [[0,2,1,3,8,4,12,9,19,24,22,6,13,10,37,14],[30,7,36,33,26,38,54,61,16,294,25,44,42,48,32,23],[41,58,39,28,56,62,74,31,47,55,45,59,78,279,280,617],[49,57,81,82,46,53,68,91,108,112,131,136,275,276,277,278],[281,287,308,374,377,378,381,384,395,404,405,430,446,454,486,493],[534,547,618,621,624,824,63,64,75,79,106,109,125,130,233,285],[332,342,345,349,366,389,392,393,396,425,426,440,441,800,838,910],[51,69,83,107,110,124,129,132,134,157,161,165,169,221,232,236],[259,264,272,273,274,284,288,289,290,291,293,297,298,299,301,311],[316,317,318,320,323,324,325,326,330,331,339,364,373,376,379,431],[437,442,455,461,462,463,464,466,470,472,479,506,507,533,552,553],[558,563,565,569,576,583,584,585,597,616,619,620,622,623,633,645],[649,661,666,667,668,684,702,708,709,713,716,718,730,739,764,771],[793,901,902,915,916,929,930,80,84,127,128,133,160,162,197,198],[199,200,201,202,204,205,208,209,210,211,212,213,214,216,217,218],[219,224,225,226,228,229,231,234,235,237,238,239,240,242,243,246],[247,248,249,250,251,254,255,256,260,263,265,266,268,269,270,282],[283,286,292,295,296,300,302,303,304,305,306,307,309,310,312,313],[319,321,322,327,328,329,333,334,335,336,337,338,340,341,343,344],[346,347,348,350,351,352,353,358,359,360,361,362,363,367,368,369],[370,371,372,375,380,382,385,386,398,399,406,407,408,409,410,411],[415,416,417,418,419,420,421,422,423,427,428,429,432,433,434,435],[438,443,447,448,449,450,452,453,459,460,465,468,469,471,473,474],[476,477,478,480,481,482,484,485,487,488,489,490,491,492,494,495],[496,497,498,499,500,501,502,503,504,505,508,509,510,511,513,514],[515,516,517,518,519,521,522,523,526,527,528,529,530,531,532,535],[536,537,538,539,540,541,542,543,546,548,549,551,554,555,557,559],[560,562,568,570,572,573,575,577,578,586,587,588,589,590,591,592],[593,594,595,596,606,607,608,609,610,611,612,613,614,615,625,626],[627,628,629,630,634,635,636,637,638,639,640,641,642,646,647,648],[651,652,653,656,657,658,659,660,662,663,664,665,669,670,671,672],[674,678,681,682,683,685,687,688,689,690,691,692,694,695,696,697],[701,703,706,707,711,712,715,723,724,727,728,729,731,732,733,734],[735,736,737,738,741,742,743,744,748,753,754,755,756,763,769,770],[772,773,774,778,779,780,782,783,787,788,789,790,791,792,794,795],[805,806,807,815,816,817,818,819,820,821,822,823,825,826,827,829],[830,831,832,843,844,845,846,847,848,857,858,859,864,865,867,874],[875,876,877,880,881,882,884,892,893,894,895,896,897,898,899,900],[911,912,913,914,918,921,922,923,927,928,111,121,123,126,135,137],[138,158,159,163,164,166,167,168,170,203,206,207,215,220,222,223],[227,230,241,244,245,252,253,257,258,261,262,267,271,314,315,354],[355,356,357,365,383,387,388,390,391,394,397,400,401,402,403,412],[413,414,424,436,439,444,445,451,456,457,458,467,475,483,512,520],[524,525,544,545,550,556,561,564,566,567,571,574,579,580,581,582],[598,599,600,601,602,603,604,605,631,632,643,644,650,654,655,673],[675,676,677,679,680,686,693,698,699,700,704,705,710,714,717,719],[720,721,722,725,726,740,745,746,747,749,750,751,752,757,758,759],[760,761,762,765,766,767,768,775,776,777,781,784,785,786,796,797],[798,799,801,802,803,804,808,809,810,811,812,813,814,828,833,834],[835,836,837,839,840,841,842,849,850,851,852,853,854,855,856,860],[861,862,863,866,868,869,870,871,872,873,878,879,883,885,886,887],[888,889,890,891,903,904,905,906,907,908,909,917,919,920,924,925],[926,931,932,933,934,935,936,937,938,939,940,941,942,943,944]]
def s10_d_7_0 : List (List Nat) := decS s10_W 40 [0xa4231b7061fa4237,0x3397701fa423701f,0x60142302d601fa42,0x1423f9d601b0e423,0xa423701fbfa42370,0x701fa4237b71901f,0x6c1423601fa423b9,0x1d423634d0142360,0xb5a70614235a701b,0x77014235a7014231,0xb4235a701423395a,0x7b719014235a701f,0x14235ab97014235a,0xd01423601c3d2350,0x28c36014236cd6c1,0x3397701428c37064,0x1c01428c3701428c,0x42329701428c38a7,0x2f93706423296061,0x1436706142370614,0x3596061423597706,0x2370614233970614,0x56123605614]
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 1000 [0x5151191195119151,0xd501515119511951,0x91d91a9169da9159,0x51a91079da91d91a,0x1d91a91a91d91a91,0x91391515189d51d9,0x9515151515139513,0x9010199d5a939513,0x151a9a9d01f9101f,0x910101f91f9101f9,0xda961610030f1616,0xa9130f0610c9db9,0x616161a9230f161,0x9d05003dd9d01029,0x3d0a901003d0101e,0x20f0a90a90a90100,0x1ad1598590adf9d8,0x85985983ad2ad515,0x1330f82980b9d8a9,0x915a90a90a981298,0x9a9e9a969e9a9e9a,0x9e969e969a98a91e,0xa9e929e90a9e969a,0x1c90c90c9010150,0xc9dc9a90c90c908,0x791379679320f0a9,0x95ad4ad3da379313,0x6ad3637967967967,0x530f343d430f07ad,0x18ad209920f0630f,0x960900901209102,0x2da43d2daaad9ad2,0xd10090090606730f,0x830f0606010cadba,0xad8ad12a31dad0da,0x1d31191193153d3b,0xd131cad231793105,0x3d310fad31d913ea,0xd0bd102124ad1d96,0x3139139139053d1b,0x175ad109012bd51d,0x63d133bd01f9010,0x301930f30301f91,0x15bd3034bd019ad,0x8c2d8030303010c9,0x3d298029876ad859,0x6bdc2db30fa30f84,0xbd51d18bd35987bd,0x598598598bbdabd9,0x93dac30f3da30303,0xa38369e93e93da3e,0x3dad03aad293e93d,0xfc90369e93e93da,0x690c903cbd0c90d3,0xc90c9077adc9080,0xc914ebddbd141403,0x2141f30fe30f4c91,0xd214073d109273d1,0x904c9040f1c921fb,0xf14040104040100,0x21535383d170cd14,0xcd2109dbd17a11cd,0xcd240f1212121212,0x10ebd175cd4cd123,0x91712183d71073d7,0x2121021c9212101c,0xa1ca340f1ca12121,0x10fbd99101ca199c,0xa3d1493d141ca199,0xc5c314c313c43b3d,0x53537c141415b4b6,0x157cd318a6cd18a1,0x8cd54a061d31c3d3,0x3d7c3c5253d50b4a,0x13951e3dd3d58c2c,0xd004df3d54541195,0x10540a54514d259c,0xb34d24d2bcdacd4a,0x4d20bccd50b244d0,0xd427c7a3cdcd20b5,0x201dd0ddfcd242ec,0x8a205429c45052dd,0x3154dd31793dd18c,0x138a0231364d18c2,0x440f3493496dd5dd,0xd74d38a4a8c2540f,0x4d21317dd394d184,0x31d508dd2032313a,0x4d579159dd1954a5,0x154500a57547c4db,0xdd4d64d583d7531d,0xbddadd5051f951e4,0xcdd1914147919794,0x419474d24df4d195,0x9791979197919479,0x91979405d1419791,0xfdd19eddddd71d07,0x32ed1ed190ed34c4,0x94c4d4d84d34dd3d,0x3ed379195a315d47,0xd91d6ed5ed81d4ed,0x8ed197e]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := decS s10_W 40 [0x1d614237061230a6,0x423706142360d703,0x370614238a71c061,0x61423b971906142,0x7c14236067c14237,0x142364a06142370,0x230b60614230b74a,0x38b60614238b7014,0x8950142892960142,0x29701423a6d60142,0x6da014236da01423,0x3b142329701423cc,0x231b29603b142360,0x4329670142329704,0x9297014329596701,0x6051423297014233,0x1230a2960512329,0x38a2971c01423297,0x9719014232970142,0x501429b501423b92,0x60c01423601d0d23,0x42f931b701498d23,1]
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 1021 [0x44de3d3414794794,0x1d9ed03414e4d94d,0xa95420f0bedaed3a,0x7919579197ddf4d5,0xf640fded5ced119,0x40f379379309d374,0x9379ccd309d940f8,0xdfedeed379197931,0x1951912121197919,0xfd193119791979,0x1979019519019302,0x92fd1191fd519d2d,0xf31925d519993fd1,0x917919d2d7919a40,0x197919a4d54d9919,0xd44fdb1d01791979,0x58fd7fd325c6fd5f,0x15d405d35d9fd53,0xacac5c4191191808,0xcbc3045d232afd03,0x5d5234051230a25c,0x4ac0b190bbfd325,0x6c4dc320500a5203,0x203ac6c4c90c9042,0xdb40f339d30cfd23,0x191dd0dd38a34339,0xfddfd5ec30ced30b,0x1040403c40f0403e,0x1dafd04cc3ed9cd0,0x5d5252541dd40f54,0x5baeed5ba9ed4ed3,0xfddfd04df3d54b19,0xfe40f41d305c1d2e,0x24b41d251d5baf40,0x1d71d2e1dd1d561d,0x2bab1d2ba2a1dba8,0x1dfc2ca050fba2ca,0x34938a31c3c1decf,0x3530379fa3150f19,0xd23faded32dd231c,0x243121c00effd3c1,0x26350f250ffa2134,0x21dc24269450ffa6,0xa359dfa1c0ac1d24,0xdbddadd14d231c2f,0xfd2fa2aedfa5eddd,0x955d5e2d5cfd45d4,0xac4db4d5795550f1,0xed6ed8dd575e2d30,0xeffd505bfed50b,0x5b5710d0690600d0,0x20e10e93d14191d0,0x160e50e440e30e14,0x3d850f750f650f14,0xea0e90e80e70e149,0xee0e4d0ec0e14b0,0x10cc1950f0e2d0f,0x2da3d10e111d102d,0x1e17a212121012d1,0x11d20d4b321e11e0,0x1209265d1212a3d1,0x251e141e31e2065d,0xaa50f12ca261e121,0x2490a24971e75d2c,0x16916b50f111d1fc,0xe1a2d1222d111ddc,0x1712d32d12db3d20,0xc50f81e85d17a85d,0xa1e91e5b30d7d50f,0x401009071b3d701,0xe0710d00906b1e01,0xe14a141410cd41c1,0xe3cde50f10214a70,0xd40d127c3ce1ed1,0x130e7a20d4b395d4,0x50f085d2014a7c3c,0x2ef1e7a160f060ff,0xd212c5d1b5da5d20,0x14124924912e21d5,0xf12e5d1018a17a14,0x31d80e131d2cd260,0xe22e17a40d1065d1,0x5d40d1715b30d732,0x41691b916990e14f,0x141031e169b91b91,0x91b91b91a5d42eb9,0xe462eb952e06d41b,0x360fb95a34ca0e40,0xe22d41e01e02d35a,0x2eb972e34c4b1e81,0x5de5db5d95d392e8,0x1b2eb9a2e16d414f,0x14141051e14b0e14,0xd1b910c0e1014c5d,0x91210b91b9102119,0xfb91c2eb949b91b,0x101b9d0e101b9146,0x9d2e1b91061e1d2d,0x1b91d5d99199e2eb,0x45c080e0e50e41b9,0x1c1e091e75d211e0,0xd50d30d1210a24b0,0x13e125c03ef2e410,0x1b91443e33e23e4b,0xc220d0160d60d4b9,0x90f0e60e405b121f,0xa1e71e221e046c0c,0x1b915b63e53e2140,0xd16d406d26c460d,0x3e73e4ead69de8d6,0xc3eb3ee8da3e93e8,0x604ef3ee3ed3e464,0x2926d4fad79df0d4,0xa29126d24e14e36d,0x4e29f0d4d1d34e10,0x60ff0d29b929f0d4,0x454e040100d04b95,0xd3e14dd373e13140,0x315364e1491026d3,0x312]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := decS s10_W 40 [0x231b5977014231b7,0x1b701423391b7014,0x14231b8a71c01423,0x1426a50142f96a60,0x42f937014f935960,0x12d709a1423609a1,0x142f933960142f93,0x142f93670142f937,0x142f9377014f9367,0xf930a60512f93605,0x370142f9320d7012,0x42f937b7190142f9,0x7014285701428601,0x7142359670142359,0x143396701423397,0x7051236705142377,0x142320d7701230a6,0x238a71c701423770,0xb799d70142377014,0x701fb4237701423d,0x14237b7197014237,0xb4237701423b9770,0x701e]
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 995 [0x924a583e4924a492,0x954e36d20912e3e3,0x74e24900d2490a24,0x2492d92125252549,0x21212a94e17cd84e,0x12f3e1218a1293e1,0x5a3e707057d1d572,0x24e14e701704ef9,0x4e7572a15a4ed957,0x20fb2725763d515b,0x22ad92d9219b3efb,0x212d92afb02d92fb,0x99d9992d92d92521,0x99d915d999d9660f,0x9919c3e990992ad9,0xd9044e992ad999d9,0xa2d02ad9991992a,0xf1e4e010d4ec4e1,0x4e64e6cd10860f76,0x5e35e25e15e05e0f,0xd46d010a2d155e4,0xfb3046d3c4e021d7,0x3131321d065e3030,0x85e75e21d4313431,0x5eb5ea5e95e046d3,0xb9960f0e5e3d5ec,0xc30434bc03bc0b93,0x303d4e03aa60f0c,0xd101021d0f5e303,0x5e116e06ef4e04a8,0x12c3d126eb60f027,0x36e61d30366d56d0,0x76d1056ec60f46e1,0xd60f85e76e066e53,0x9105e0410286d86e,0x3aa5e95e06909a06,0x109a0e60f9a09a04,0x70d315ee4edb09a0,0x2dc5eb5e65e3439b,0xff60f9a96d34f5e0,0xd96e9a3ab80d0070,0x80d070d386d76d56,0xf0db0a6e9a03a6d,0x30103ad5e125e022,0xe03a0db0303a170f,0xd030303ae5e30335,0xbc02c6eb6e45e0c2,0x61d366dd6e270f02,0xe6e303030a6db6d,0x3030355e03a03f6e,0xf370faa3b53b030,0x3b23b670f570f247,0x1ed1eacd520bd5aa,0xd5c6d276e46e06ef,0xa17e07e2d6de6dd6,0x7e2aa37e2aa227ea,0x87e77e267e57eaa4,0xf3bc6df6da7e97e,0xa70f970f870faa77,0xf3bd70fc70fb70f,0x8cd1cd1bd89daae7,0xb16e74e02ee1ebcd,0xec7eb7eaae6df6d3,0x8e18e08ef7ee7ed7,0x10907d10148e38e2,0x20216b2121f6d212,0x90d6b8cc6d14a121,0x5010227d00917d02,0xd6b05040d520e6d,0x4a47d015037d57a,0xe07e8b6b02b0dd6d,0x91a5d24d093909b7,0x939093909010153,0x8e49093909390939,0x3988e78e68e71d45,0xf70f39a8e23998e0,0x17e8b13957d5080f,0xb5d95d34dd3d2c7e,0x6d76d56dc8e39b8e,0xaba0db0da0d90d28,0x2481d2d8e4209b0d,0xe29e19e09ef8ee8e,0x67d2280f180f3939,0x98b0929d90d9b239,0x4de3d2d7e27e29d0,0x24920120102c5d14,0x9e5492149e249a1d,0xd24928b39269e125,0x9e7e249380f24977,0x9e24923923920214,0x2020202390f7e207,0xe010090392023920,0xd03908e37e010289,0xd9903903901d5d54,0x3d47e213d1099eb1,0x205252513d480f21,0x39f2d3912099a209,0x9392580f39093909,0x3967e57ef2d09390,0x939010112edcd09,0x9eb9ea9e09390939,0x8e2e9e0f2d01d9ec,0xe020287d019c0501,0xe2b2d0ae202009f9,0x66d2b2d1ae2b2d28,0x2082097d252ae210,0x94210a24a7d24239,0xe39493ae149b7d54,0xa29492949090494a,0x938e294932d29490,0x9e929520f4902934,0x2020205ae2949294,0x2020202048e206ae,0xa27a9c254977e249,0xf2392723ecd2527,0xdd8e58e209292d68,0x2497aefca9e292]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_3 : List (List Nat) := decS s10_W 40 [0x42392d74a7014237,0x3996701423997701,0x23501ca235960142,0x970162d2359601ca,0x5b1423605b14235,0x3959701d3d423597,0x9614233959601423,0x514235970143395,0x1230a59605123596,0x35970142320d5970,0x14238a5971c0142,0x42359701fb423597,0x97014237b5971901,0x13a2339601423b95,0x252d3396013a2350,0x4236079142339701,0x7014253d33970791,0x512339605142339,0x33920d70123390a6,0xb719014233970142,0x1421a3601423397,0x9051423701423e96,0x914236051423b971,6]
set_option maxHeartbeats 0 in
theorem s10_l_7_3 : LevelN true s10_T 7 s10_d_7_3 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 980 [0x2eb780f2eb87e2eb,0x92db9e2ba297d525,0x93a14df1d7ae2392,0xf39b7d5880f49eb4,0x6d29490949d49980,0x52954997e2949eb3,0xae2949c9e2949d49,0x23921b20527a2cb8,0xefcd25cba7e2cb3a,0x9e21bf8e78e37d66,0xd2120dcb8aef1dd,0x80f9a21b120a80f0,0x132d200af1d21b2b,0xf3d22bd99d1bcb02,0xe37d36e84e20d04d,0x49e1b09ee8e88e68,0x5aea7d99e21b79e2,0x5dd07daae9ae1691,0x3dd16a20f2c7dbae,0xaec80f6cae07d94e,0x1be1610befaeeaed,0xd80f106dd1092be,0x1213a21be9ae1029,0xf21c7d21218a212,0x23431343131313b2,0xf136be15be4be3be,0x369090f1f80f6e80,0x48bed7d2317be216,0xdc22beaae14ec0a2,0x218a21190f212121,0x126e0121290f2121,0x9be010173be10cae,0xd6b01264d12abe01,0xb56e390f103f7de7,0xf008d13cbe5bbe6,0xddbe06b2bae86e49,0xa4be169189169118,0xd1391590f8918913,0x8901891891891074,0xe23a2db70d19b892,0xc7d8928d23a22d5b,0x890f790f690f8926,0x4d329b8b90d2990f,0xd270d1ebe89e5d8,0x9fbe2118d08de7d9,0x913a6be109a90f18,0xb90f212094d19b10,0xe121216918918921,0x8912121219b120c,0x1202020289089202,0x1997be108910090,0x30890a4d1021ce01,0xd32ce0106ae3dae0,0x20303013ce030138,0xd25902eae820223d,0xe223d4210a2124d7,0x5ce2121f7d223d4c,0xb31ec37b289206ce,0xb8be36903faee937,0xce89317ce37b2937,0xae22932932931038,0x2020202020be0200,0x4cdace9ce06917d0,0x6c20f48dbbe022e5,0x17d0a4e32e9dd5cd,0x6ccebce0c90f69be,0x51d90fecedce0090,0xce9ce47d27d01051,0x51575f90fe90f07d,0xf48d0a0ffcecbe0,0xbda9d02a0f1a0f12,0xfb4e30dc4db4d73,0xd0d1d0de430d0a3a,0xde1dedbeabe47d27,0x5a0f64a0f073de2,0x750d067a0f696a0f,0xce02010d707450d0,0x58a0f0715707ecea,0x690f906903907030,0x9a0ff90f907b1de0,0xf90f90105f910f90,0x708bb0da0dab4de0,0x958d0791d02defce,0xba0faa0ff90648df,0xabdb80d0da0fca0f,0x6def95def5dd4d7,0xd08de7db0da0d80d,0xe8def97de0768d18,0x90ab009ea0f09d,0x701071e4d7073de,0x20ab0715707fa0f,0xe029070107069089,0x6e0b0f0750d059bc,0x8d5151f7dbdeadee,0xde07157d6e070706,0x307069cce02907c,0xb0f17b1691610707,0xdedde31616cdd101,0xb0f2b0f0512a62ce,0x162a2c04b0f57d53,0x2a51512a42e1f4d5,0xee40eefdebb62a2c,0xdde405d598592ee1,0x594843ee71d1fde8,0x4848598598598594,0x4859878d284ee080,0x40690c9069015ee0,0x6d40c9069c90c90,0xc9040c900eec9ede,0xf052eedd1a066ee0,0xa069060698e015b0,0x4ee01]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_4 : List (List Nat) := decS s10_W 40 [0x5121a3601423a96,0x1905123605123e96,0x569123605123b96,0x901230a605123a96,0x73d2360123b90a61,0x4236014255d36014,0x3601dfd423656d01,0x14232cd601425ed,0x4237b7191c014237,0x23601423c2d61c01,0x6014242d36014b0d,0x9014238a704c1423,0x261d5014238a7b71,0x1435000d14236014,0x2d501423b2d6000d,0x236014d12350143b,0x5190142096190fb4,0x1901422a37014209,0x1901423701422a36,0x34971901423cc74a,0x3701423496190142,0x1423ec754d190142,0x190]
set_option maxHeartbeats 0 in
theorem s10_l_7_4 : LevelN true s10_T 7 s10_d_7_4 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 981 [0x57d27b0f6b0f120c,0xc62026966918b0f,0xa8e2062efdd2669,0xee78d26690c694de,0x35a35a31a36d20f6,0xf9b0f96d342d61a,0xedcb0fbb0f28dab,0x165deb8e342d672e,0xbb62c9ee68ee7ee3,0xf42d6bb2a5adb0f,0xc0f0c0ffb0f58deb,0xbb2c3c0f2c0f67d1,0x42d692e82e2ed1ed,0xbb2a6deebec8e96e,0xeedee4cee6beeaee,0xd2a6daee87ee15de,0xfe22d81d0fefee68,0xfec0dc0d45942fe1,0x25a4c0f85fe24fe3,0xd06fe202d0485928,0xc925a04c0d7fe291,0xbeec98ee16d45a2,0xf09fe28fe0c0d402,0xf96d0a2e7ed1a620,0xd8c0f7c0f6c0f5c0,0xfbe29e19e0cee658,0x5a01a5a9c0f1a7de,0xd68fe01a4fe3fe06,0xfac0f28d20c52d52,0x1adc0fcc0f67dbc0,0x20c52d61a26925a2,0x9e2a6e9ee6b2e8ed,0xfe5fe26969de8de3,0xeafe459459452d69,0xfe1a1d21cfe020bf,0x401ffe040404efed,0xce359e5345895340,0x77d5034158951350,0x14891891405ec0f3,0x41469e1410fc0f14,0x2910d0f029040890,0x89042d0f1d0f177d,0xd0f0489089290890,0x11a4d0f140404013,0x601a5d0f06016010,0x80000f290605151,0x82908100f291029,0x8290829029029029,0x290e90291200f290,0x90e90290e90e9290,0x6069016d0f02902,0x6e20f060c2e0fd26,0x5109015d2e11fd51,0xd0f25d51a7d0f090,0x96091091a9d0f8,0xaad0f161400f300f,0x616102fd10910911,0x9659720f03500f01,0xf1bd0fe2e3fd995,0xd0fed0fdd0f25dcd,0x596596591ce89e0f,0x9959099590996596,0x99059500f300f059,0x700f600f0690e0f0,0x990808800fb1d108,0x991900f990590990,0x9903400f0990e90,0xbdd9d040990990e9,0x9d504042cee9e044,0x38d39c50405bd3e,0x3095040893089504,0x9c042e0f1e0f0401,0x87d141010914138d,0x4014087d14141410,0xa00f043cef9e0890,0xf3e0f0c00f29b00f,0xe0f5e0f4e0f1ad00,0x29e0f8e0f6a7e0f6,0xf9d6a01d2ae0f01d,0xadeb6ef2e5fd26bd,0x110f010ff00fe00f,0x6adee1ee310f210f,0xf26a600f26a2afe,0xf42610f510f6a41,0xe0f488d98d88d2a0,0xf6aee0fde0fce0fb,0xa41f0f01d0f0ffe0,0x6e03e6fd47bd0ad6,0xeee2eebde4ce1aec,0x700f000f6a4bfe6a,0xfe00fd0d98d401d4,0xd02020bc20802f00,0x13e7fd8bd1ad2b62,0xe62d123810f710f2,0xf3a10f910fcfefe,0x14cc1a8db8da8db0,0xd30fe2ae8fd1014,0x72d010f272db8d3d,0x10f2710f72d2f0f2,0xb10f2ba22be1d258,0xe0d2145da7d2826a,0xf82d0d23f0fe0d2,0xd0a75dd7d25924f,0x10f2123e0d110f2e,0xea22be10f21d10fc,0x9ea7f0f6f0f85f0f,0xd0d62d0202050d25,0xabd2ad310f210f2b,0xfe1d2562d233e9fd,0xfeadfe1fed10fc10,0xdc8dc00f7020ff10,0xfea0ae1d52bc8dd8,0xaf0fea6569f0f8f0,0xe0570510d0de7569,0xad5ea2b0b6d75434,0xe23e35d57bbd9bd3,0xe76ce5ce97db6d43,0xfea7efeea2fe3e,0x233dd8d72b7800f1,0x933dbf0f233d410f,0xfcf0ff10f2910f85,0x85978d2028259df0,0x9859ff0fef0f8f8d,0x8610f510ff8d5985,0xfe10fb10fa10f59,0x9909959859859802,0x990]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_5 : List (List Nat) := decS s10_W 10 [0x423b961901423b97,0x5d3601491d236190,0x7b601c0d23501427,0x14ab23b970423b9,0x243d3b97014ab236,0x14243d36014]
set_option maxHeartbeats 0 in
theorem s10_l_7_5 : LevelN true s10_T 7 s10_d_7_5 := levelStep_fast (nl := 748) (nx := s10_x_6) (decH s10_P_7 166 [0xdac2098d2402020,0x420c0d20d8db8d6,0x340c8d29a8d88d04,0xd357ce3b7d534535,0x503482d589389582,0xf200f82d405ec30a,0x1032d14001f14900,0x4aef6e464143ae14,0x204d00f046cde8ce,0x20f2020101f20201,0x52cbd50301f201ff,0xf89202063e53e55d,0x21afc0a21a202401,0xfe6fe5ee02120920,0x20202000d20202f,0x11adc1091612501f,0x27fe10bfd10109]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (((((s10_d_7_0 ++ s10_d_7_1) ++ s10_d_7_2) ++ s10_d_7_3) ++ s10_d_7_4) ++ s10_d_7_5)
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_7_0 s10_l_7_1) s10_l_7_2) s10_l_7_3) s10_l_7_4) s10_l_7_5)
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 210 = s10_d_7.length := by decide +kernel
def s10_P_8 : List (List Nat) := [[8,12,32,2,0,30,14,44,105,37,90,100,101,104,227,228],[284,288,300,301,302,303,397,398,24,78,79,102,103,247,251,254],[257,121,155,156,197,198,199,200,204,205,206,207,211,212,213,214],[215,216,217,218,222,223,224,225,226,229,230,231,232,233,234,235],[236,237,240,241,242,243,260,261,262,263,264,265,266,267,268,269],[270,271,276,277,278,279,280,281,289,290,291,292,293,294,295,296],[297,304,305,306,307,308,309,312,313,314,315,327,328,329,330,331],[332,333,334,335,336,337,338,339,346,347,348,349,350,351,354,355],[360,361,364,365,372,373,378,379,386,402,120,122,201,202,203,208],[209,210,219,220,221,238,239,244,245,246,248,249,250,252,253,255],[256,258,259,272,273,274,275,282,283,285,286,287,298,299,310,311],[316,317,318,319,320,321,322,323,324,325,326,340,341,342,343,344],[345,352,353,356,357,358,359,362,363,366,367,368,369,370,371,374],[375,376,377,380,381,382,383,384,385,387,388,389,390,391,392,393],[394,395,396,399,400,401,403,404,405,406]]
def s10_d_8 : List (List Nat) := decS s10_W 20 [0x14235a601fa4236,0x6061423601428c36,0x6014231b60142329,0x9670142360142f93,0x3601423396014235,0x230a505123505142,0x142360142320d601,0xb4236014238a61c0,0x237b61901423601f,0x1423b96014]
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 210) (nx := s10_x_7) (decH s10_P_8 619 [0xeadacaba3212114d,0xfa54d44d34d10121,0x1064d1219a2b1b0b,0xb4b3b3219a84d74d,0xab9b8b7b21216b5,0xb4da4d02094d1029,0xfbeb30dbcb3bb03,0xc6959bb03bba539,0xc57c6c5c4c3c2c1c,0xc9c51d4d51c4d508,0xde4dccbc0692959a,0x35d25d15d4a05df4,0x13530355d45d295a,0x65d6a33969595313,0x9032995d85d7a75d,0x10d00dfcec3dc695,0xd50d3040d30d20d,0x39a5d03980d70d06,0x7d5dc5d0270b5d10,0xb0da0d90ddc04bca,0xe5d2a0e0dd0d7c0d,0x731313733a793f5d,0x4026d6a316d06d03,0x1df0d90d0c34989,0x1d31d21d8947911d,0xd36d0a71d61d51d4,0xec2c1ccb5bdaf946,0x9911d01df0da0dfc,0x1df9c949b9c9b9a9,0xd1dc1db1da1d91d8,0xf1de1d166df9156d,0xd4a86d076d12d02d,0x93a93a99b6da6d96,0x313d6d1c6d3232a7,0xd7a307df6d032e6d,0x4c3c33a0aa999017,0xd22da99979b0d00d,0x2d72d62d52d42d32,0xd2dc2db2da2d92d8,0x7d4240ac9b949e2d,0x7d04247d41437d12,0x2a894077d5a467d5,0xd10d5cdb6bea449,0x42d32d22dc9b989c,0xd33d23d13d03df2d,0xd120d6c021211943,0x2d52d81d21d97d87,0x163d53d02121212f,0x7d30d7c019b7da7d,0x3d62d91d31dd7d1c,0xf7d1e7d83d73d020,0x1d40d8c08a21928a,0xa3d93d13d72da1d4,0x38d28d019118d08d,0x123d82db1d51d01,0xd50d9ceb12124d01,0x58d148d92dc1d4d0,0x1268d10c3db3d412,0xa21098d88d78d1aa,0x1d4e0d60dacfb21a,0xe3dd3d42121a2dd,0x8db8d07bfa4a8d08,0x10b2de1d4e8dd8dc,0xaf3d08040202f8d0,0xbc08b0b0919d09d1,0xd33dc2df1d61d70d,0xd7a59d4a49d39d29,0x93d0973d53d79d69,0xd09189dd3db3d090,0xe98d9e9d9f3d0199,0xa0260c9d1b9da9d0,0x2d02d71d09b1b601,0x804d0e3dc3d643dd,0xadf9d5ae9dd9d6a4,0x41ae9d964141460,0x12d480dcc0ab2b48,0x9040a3d83d63de2d,0x4de9d]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
theorem s10_n_8 : 20 = s10_d_8.length := by decide +kernel
def s10_P_9 : List (List Nat) := [[32,154,197,198,199,200,201,202,203,204,205,206,207,208,209,210],[211,212,213,214,215,216]]
def s10_d_9 : List (List Nat) := decS s10_W 1 [0x14235]
set_option maxHeartbeats 0 in
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 20) (nx := s10_x_8) (decH s10_P_9 22 [0x9291909876543201,0x9a99989796959493,0xc9b]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)

def stop_T : Nat := 1383519038813044732
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,22,23),(1,0,2),(2,0,4),(3,0,8),(4,2,18),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[5,2,3,1,4],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[5,2,3,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,28,30,34,35,36,37,40,41,42,43,44,45,48,49,52,53,56,57,60],[0,1,16,17,18,19,23,24,25,26,27,29,31,32,33,38,39,46,47,50,51,54,55,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,268435456,1073741824,17179869184,34359738368,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [1,2,65536,131072,262144,524288,8388608,16777216,33554432,67108864,134217728,536870912,2147483648,4294967296,8589934592,274877906944,549755813888,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 268435455 36 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P_10 : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [0x5432106]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_10 1 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17063225034896506883
def wit : Circuit := ⟨[⟨.and, [0,2]⟩, ⟨.or, [1,3]⟩, ⟨.and, [6,7]⟩, ⟨.and, [4,5]⟩, ⟨.or, [9,2]⟩, ⟨.and, [5,1]⟩, ⟨.and, [11,10]⟩, ⟨.not, [7]⟩, ⟨.or, [13,4]⟩, ⟨.not, [10]⟩, ⟨.or, [15,8]⟩, ⟨.and, [14,16]⟩, ⟨.or, [12,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 22) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130964__k13

theorem PEqualNP.Outside.V_meta_130964__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063225034896506883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063225034896506883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130964__k13.upper, PEqualNP.Outside.V_meta_130964__k13.lower⟩
