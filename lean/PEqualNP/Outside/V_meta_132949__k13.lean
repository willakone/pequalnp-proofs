import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_132949__k13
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
def s0_T : Nat := 787579002338282222
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s0_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s0_P_3 : List (List Nat) := []
def s0_d_3 : List (List Nat) := decS s0_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_3 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12316407014408104684
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s1_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s1_P_3 : List (List Nat) := []
def s1_d_3 : List (List Nat) := decS s1_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12172289627275438316
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s2_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P_3 : List (List Nat) := []
def s2_d_3 : List (List Nat) := decS s2_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 211109453807616750
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64,128,512]
def s3_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P_3 : List (List Nat) := []
def s3_d_3 : List (List Nat) := decS s3_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_2 : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 16782920098433788136
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128]
def s6_QM : List Nat := [1,2,4,16]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := []
def s6_d_3 : List (List Nat) := decS s6_W 1 [0x2103]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7378697629483820646
def s7_R : List Nat := [0,1]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 2 2 4 5 15 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s7_P_2 : List (List Nat) := []
def s7_d_2 : List (List Nat) := decS s7_W 1 [0x102]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_2 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 619254397835675800
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (67555025218437360,3,[0,1],true) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(67555025218437360,3,[0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128,2048]
def s8_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0xb0b0b0b0b0b0b0b0,0xd0d0d0d0d0d0d0d0,0xff22ff22ff22ff22,0xff44ff44ff44ff44]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 5 [0x9210430910432544,0x292104318041]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[0,1,2,3,4,5]]
def s8_d_4 : List (List Nat) := decS s8_W 4 [0x1065325105321045,0x32107532]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (decH s8_P_4 6 [0x543201]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,1,2,3,4]]
def s8_d_5 : List (List Nat) := decS s8_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decH s8_P_5 5 [0x4321]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 16999096179132787688
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (6124988953138320640,3,[1,2],true) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,3,1],false),(3689348814741910323,3,[0,3,2],false),(6124988953138320640,3,[1,2],true)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15],[0,1,2,4,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,4,16,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x5454545454545454,0xfcfcfcfcfcfcfcfc]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 1 [0x21044]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[0,1,2,4]]
def s9_d_4 : List (List Nat) := decS s9_W 1 [0x251035]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decH s9_P_4 5 [0x20130]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[0,2,1,3,4]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [0x21034]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decH s9_P_5 8 [0x10102430]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9845019008500271264
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,2048,32768]
def s10_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 12154274953883855020
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_3 : List (List Nat) := []
def s11_d_3 : List (List Nat) := decS s11_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9838290340934099184
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(14757395258967641292,4,[0,2,4,3],false),(47851476196393130,3,[1,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,13,15,19,23,27,31],[0,1,2,3,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,8192,32768,524288,8388608,134217728,2147483648]
def s12_QM : List Nat := [1,2,4,8,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f00000f0f0,0xcccc0000cccc0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 1 [0x14034]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[4]]
def s12_d_4 : List (List Nat) := decS s12_W 2 [0x215035216405]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decH s12_P_4 1 [0]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 2 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [0x216505]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 2) (nx := s12_x_4) (decH s12_P_5 8 [0x2530140]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9262356915991249034
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,32768]
def s13_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12144133196065841356
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (187647121205930,3,[2,1,3],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (868082074056920076,3,[3,4,0],true) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[1,0,4,3],false),(17361641481138401520,4,[0,1,3,4],false),(14757395258967641292,4,[3,4,2,0],true),(264913582878960,3,[0,1,3],false),(187647121205930,3,[2,1,3],false),(868082074056920076,3,[3,4,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(0,[]),(1,[]),(4,[]),(2,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,6,7,13,15,19,23,27,29,31],[0,1,4,5,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s14_QM : List Nat := [1,2,16,32,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccc0000cccc,0xf000f000f000f000,0xff000000ff00,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a,0xf000f000f000f00,0x8888888888888888,0xcccc0000cccc0000,0xcccc00cccccc00cc,0xffffff00ffffff00,0xaa00aa00aa00aa],[0xaaa0aaa0aaa0aaa,0x5f005f005f005f00,0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xaa00aa00aa00aa00,0xaaaaaa00aaaaaa00,0xcc00cc00cc00cc00,0xf500f500f500f500,0xffff00aaffff00aa]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [0x364904]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[6,0]]
def s14_d_4 : List (List Nat) := decS s14_W 13 [0x531208951402955,0x4205120095531e92,0x2019551439085f91,0x5593620531207951,0x2c953120a9536207,0x3144905314]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decH s14_P_4 3 [1]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 13 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[0,1,2,4,3,6,9,11,12,14,15,5,7,8,10,13],[16,17,18]]
def s14_d_5 : List (List Nat) := decS s14_W 14 [0x5312099531420296,0x9631420b96312009,0x863142d906314206,0x2056142390531420,0x5316205142055314,0x7659314206312019,0x31420]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 13) (nx := s14_x_4) (decH s14_P_5 47 [0x9242649101390150,0x8605170303704035,0x8981279119090469,0x19992912093]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 14 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[18,19]]
def s14_d_6 : List (List Nat) := decS s14_W 1 [0x314205]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 14) (nx := s14_x_5) (decH s14_P_6 29 [0x930187260512324,0x105914939329019,0x897969]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 1936014431051717342
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[3,0,1],true),(6148914691236517205,3,[2,1,3],false),(14355442858917939,3,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,6,7,9,11,12],[0,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,64,128,512,2048,4096]
def s15_QM : List Nat := [1,32,256,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x5050505050505050]]
def s15_P_4 : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decS s15_W 1 [0x321045]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_4 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[2,0,1,3]]
def s15_d_5 : List (List Nat) := decS s15_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decH s15_P_5 5 [0x3120]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 7563394460344030
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,4,[4,0,3,1],true) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (219043332147,3,[0,2],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (56075093029632,3,[0,2],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (14355223815585792,3,[0,2],false) := mkSlice (w := 16) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[4,0,3,1],true),(6148914691236517205,4,[2,1,3,4],false),(12297829382473034410,4,[4,2,3,1],true),(219043332147,3,[0,2],false),(56075093029632,3,[0,2],false),(14355223815585792,3,[0,2],false),(71777214294589695,6,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(0,[]),(6,[]),(2,[]),(3,[]),(5,[]),(7,[]),(7,[(0,0,2)]),(7,[(1,0,2)]),(7,[(2,0,2)]),(7,[(3,0,2)]),(7,[(2,0,2),(1,4,1)]),(7,[(2,0,2),(3,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,6,7,9,10,11,12,14,15,17,19,20],[0,5,8,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,64,128,512,1024,2048,4096,16384,32768,131072,524288,1048576]
def s16_QM : List Nat := [1,32,256,8192,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 14 14 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0xff000000ff0000,0x3030303030303030,0x5050505050505050,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xcececececececece,0xfafafafafafafafa,0x2222222222222222,0xdcdcdcdcdcdcdcdc,0xfcfcfcfcfcfcfcfc],[0x3232323232323232,0xecececececececec]]
def s16_P_4 : List (List Nat) := []
def s16_d_4 : List (List Nat) := decS s16_W 4 [0x5503292650409755,0x1856504591]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_4 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[0,1,2,14,17,3,15,16,5,6,12,13]]
def s16_d_5 : List (List Nat) := decS s16_W 15 [0x430927604309156,0x4389126043931496,0x1219660469121960,0x9312660431279603,0x4329250432912603,0x6604127560418550,0x8660435912603125,0x312]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decH s16_P_5 26 [0x1216195050931830,0x4740632042927]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 15 = s16_d_5.length := by decide +kernel
def s16_P_6 : List (List Nat) := [[2,0,1,5,4,6,3,8,9,10,11,14,15,16,18,19],[21,24,25,26,28,17,20,22,23,27]]
def s16_d_6 : List (List Nat) := decS s16_W 9 [0x431249604309126,0x439312604312196,0x2604312860431256,0x2650431276046931,0x31]
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 15) (nx := s16_x_5) (decH s16_P_6 115 [0x1413230391312931,0x5c9401449141024,0x9369759045607057,0x635358382d935324,0x620921f9e9427983,0x20a909998924291,0x198904056019050a,0x43012121324259b9,0xb9a9796919903910]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 9 = s16_d_6.length := by decide +kernel
def s16_P_7 : List (List Nat) := [[0,7,3,14,15,16,17,18,19,20,21,22]]
def s16_d_7 : List (List Nat) := decS s16_W 1 [0x43125]
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 9) (nx := s16_x_6) (decH s16_P_7 19 [0x1190902018765430,0x291020]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 9998143732328729280
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(12297829382473034410,3,[1,3,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,9,11,15],[0,1,2,3,4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,2048,32768]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c0]]
def s17_P_3 : List (List Nat) := []
def s17_d_3 : List (List Nat) := decS s17_W 2 [0x1052410344]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[0,1,2,3]]
def s17_d_4 : List (List Nat) := decS s17_W 1 [0x10324]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decH s17_P_4 4 [0x1302]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9992010175431229520
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,4,[2,1,3,0],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (264913582878960,3,[0,3,1],true) := mkSlice (w := 4) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (12249977906276641280,3,[1,4,2],false) := mkSlice (w := 9) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (13511005043687472,3,[0,4],true) := mkSlice (w := 4) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (54044020174749888,3,[0,4],true) := mkSlice (w := 6) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (17361641481138401520,6,[4,3,0,1],true) := mkSlice (w := 4) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,4,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,4,[2,1,3,0],false),(264913582878960,3,[0,3,1],true),(12249977906276641280,3,[1,4,2],false),(13511005043687472,3,[0,4],true),(54044020174749888,3,[0,4],true),(18374966859414961920,5,[0,1,2,4],false),(17361641481138401520,6,[4,3,0,1],true),(3689348814741910323,6,[0,4,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(5,[]),(6,[(3,0,2)]),(5,[(0,0,3)]),(6,[]),(7,[]),(6,[(0,0,2)]),(7,[(0,0,1)]),(6,[(1,0,2)]),(7,[(2,0,1)]),(6,[(2,0,2)]),(7,[(3,0,1),(3,4,2)]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,6,14,15,17,19,21,23,25,27,31],[0,1,2,3,5,7,8,9,10,11,12,13,16,18,20,22,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,64,16384,32768,131072,524288,2097152,8388608,33554432,134217728,2147483648]
def s18_QM : List Nat := [1,2,4,8,32,128,256,512,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 16 16 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0x3300330033003300,0xaaaa0000aaaa,0xaaaa0000aaaa0000,0x5555000055550000,0xa0a0f0f0a0a0f0f0,0xffffaaaaffffaaaa]]
def s18_P_5 : List (List Nat) := [[0,1,6,15]]
def s18_d_5 : List (List Nat) := decS s18_W 3 [0x9521305662130756,0x21400]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_5 7 [0x301210]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 3 = s18_d_5.length := by decide +kernel
def s18_P_6 : List (List Nat) := [[0,2,1,5,13,3,9,4,10,11,12,16,17,6,18]]
def s18_d_6 : List (List Nat) := decS s18_W 5 [0x6192134062134076,0x552134086213406,0x213]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 3) (nx := s18_x_5) (decH s18_P_6 73 [0x6104961501618131,0x95020090106298,0x1931010202319103,0x705940402050339,0x3902972404104105,0x272]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 5 = s18_d_6.length := by decide +kernel
def s18_P_7 : List (List Nat) := [[1,4,7,8,16,17,18,19,20]]
def s18_d_7 : List (List Nat) := decS s18_W 1 [0x213405]
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 5) (nx := s18_x_6) (decH s18_P_7 17 [0x102832765401023,1]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 12315281097321130728
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,16,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xee00ee00ee00ee,0xfa00fa00fa00fa,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e,0x2222222222222222,0x3030303030303030,0x3232323232323232,0x4444444444444444,0x4c4c4c4c4c4c4c4c],[0x5050505050505050,0x7070707070707070,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc8c8c8c8c8c8c8c8,0xe0e0e0e0e0e0e0e0,0xecececececececec,0xeeeeeeeeeeeeeeee,0xf8f8f8f8f8f8f8f8,0xfafafafafafafafa,0xff0cff0cff0cff0c,0xff30ff30ff30ff30,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 15 [0x21043108943f9104,0x643101943c91043a,0x432069432d904210,0x2049432b9044a210,0xa210435404210743,0x2a21041]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 15 = s19_d_3.length := by decide +kernel
def s19_P_4 : List (List Nat) := [[13,0,1,2,3,4,5,6,7,8,9,10,11,12,14,15]]
def s19_d_4 : List (List Nat) := decS s19_W 12 [0x9532e91053210995,0xa95321059532102,0x32108530a2105321,0x1053214053210795,0x2103953210095352,3]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 15) (nx := s19_x_3) (decH s19_P_4 17 [0x3929190987651432,0x69590049]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 12 = s19_d_4.length := by decide +kernel
def s19_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
def s19_d_5 : List (List Nat) := decS s19_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 12) (nx := s19_x_4) (decH s19_P_5 13 [0x9291909087654321,3]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12315352565576952808
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (93458488382720,3,[1,2],true) := mkSlice (w := 8) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,4,[0,3,1,4],false),(3689348814741910323,4,[0,3,2,4],false),(1095216660735,4,[0,1,2],false),(93458488382720,3,[1,2],true),(6148914691236517205,6,[1,2,3,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[]),(5,[]),(6,[]),(4,[(0,0,1)]),(5,[(0,1,2)]),(6,[(0,1,2)]),(5,[(1,1,2)]),(6,[(1,1,2)]),(5,[(2,1,2)]),(6,[(2,1,2)]),(4,[(3,0,1)]),(5,[(3,1,2)]),(6,[(3,1,2)]),(4,[(0,0,1),(1,0,1)]),(5,[(0,1,2),(1,1,2)]),(6,[(0,1,2),(1,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15,19,21,22,23,25,27,29,31],[0,1,2,4,10,12,16,17,18,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s20_QM : List Nat := [1,2,4,16,1024,4096,65536,131072,262144,1048576,16777216,67108864,268435456,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 22 22 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0x3030303030303030,0x3c3c3c3c3c3c3c3c]]
def s20_P_4 : List (List Nat) := []
def s20_d_4 : List (List Nat) := decS s20_W 1 [0x2150095]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_4 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[2,19,20,21,22]]
def s20_d_5 : List (List Nat) := decS s20_W 1 [0x215605]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decH s20_P_5 5 [0x32401]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 1 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[2,3,1,0,4,14,17,5,10,15,16,18,22,9,11,12],[13]]
def s20_d_6 : List (List Nat) := decS s20_W 4 [0x7621543062143606,0x214308621430]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 1) (nx := s20_x_5) (decH s20_P_6 62 [0x5983901823010490,0x1796923210139014,0x175109512131417,0x2960203040190095,0x2960101960]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 4 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[1,0,7,6,8,22,23,24,25]]
def s20_d_7 : List (List Nat) := decS s20_W 1 [0x214305]
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 4) (nx := s20_x_6) (decH s20_P_7 14 [0x42010201087653]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 16918593107414149834
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,4,16,32,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [0x32104]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 17219775928179683064
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s22_QM : List Nat := [1,2,4,256,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0x3300330033003300,0x3322332233223322,0x5500550055005500,0x5544554455445544,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xeeeeeeeeeeeeeeee,0xf3f0f3f0f3f0f3f0,0xf5f0f5f0f5f0f5f0]]
def s22_P_2 : List (List Nat) := []
def s22_d_2 : List (List Nat) := decS s22_W 2 [0x41834063]
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_2 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 2 = s22_d_2.length := by decide +kernel
def s22_P_3 : List (List Nat) := [[4,3]]
def s22_d_3 : List (List Nat) := decS s22_W 8 [0x4910440910423064,0x1910423184410742,0x410542391044]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 2) (nx := s22_x_2) (decH s22_P_3 3 [1]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 8 = s22_d_3.length := by decide +kernel
def s22_P_4 : List (List Nat) := [[0,4,6,8,10,1,2,3,5,7,9]]
def s22_d_4 : List (List Nat) := decS s22_W 6 [0x7509231052329105,0x3105519231052310,0x421042]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 8) (nx := s22_x_3) (decH s22_P_4 16 [0x2140193096208175,0x43]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 6 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s22_d_5 : List (List Nat) := decS s22_W 1 [0x23104]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 6) (nx := s22_x_4) (decH s22_P_5 14 [0x80761054201231]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 17216971898650294456
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,4,[2,0,1,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (22518341739479120,3,[1,4],true) := mkSlice (w := 4) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,4,[2,0,1,3],false),(4222189076152335,4,[0,1,4],false),(14355442858917939,3,[0,2,4],false),(22518341739479120,3,[1,4],true),(71777214294589695,6,[0,4,1,2],false),(18374966859414961920,6,[0,1,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(5,[(2,2,3)]),(5,[(1,1,3),(1,2,3)]),(5,[(1,1,3),(3,0,4)]),(4,[(1,1,2),(3,0,4)]),(5,[(1,1,3)]),(4,[(1,1,2)]),(5,[(1,0,3),(3,1,4)]),(5,[(0,1,3),(1,0,4)]),(5,[]),(4,[]),(5,[(1,0,1)]),(5,[(3,0,1)]),(5,[(1,0,3)]),(5,[(3,0,3)]),(5,[(0,1,3)]),(5,[(2,1,3)]),(4,[(2,1,2)]),(5,[(3,1,3)]),(5,[(1,2,3)]),(5,[(1,1,3),(0,0,4)]),(5,[(1,1,3),(3,0,4),(1,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,6,8,9,10,16,20,24,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,128,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,2,4,64,256,512,1024,65536,1048576,16777216,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 25 25 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffccccffffcccc,0xf0f00000f0f0,0x5555444455554444,0xeeeeeeeeeeeeeeee,0xffffaaaaffffaaaa,0x4444444444444444,0xcccc0000cccc,0x5555000055550000,0xfffff0f0fffff0f0,0xeeee0000eeee,0x3333000033330000],[0xeeeeaaaaeeeeaaaa,0x3333222233332222,0xaaaa8888aaaa8888,0xaaaaeeeeaaaaeeee,0xbbbbaaaabbbbaaaa,0xcccc0000cccc0000,0xddddccccddddcccc,0xffff4444ffff4444,0xffffeeeeffffeeee]]
def s23_P_4 : List (List Nat) := [[24]]
def s23_d_4 : List (List Nat) := decS s23_W 6 [0x5952041755090485,0x175504391950136,0x201765492]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_4 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 6 = s23_d_4.length := by decide +kernel
def s23_P_5 : List (List Nat) := [[0,4,7,1,2,6,26,5,11,10,25,28,3,27,29,30],[23]]
def s23_d_5 : List (List Nat) := decS s23_W 28 [0x6520483609204816,0x6f92041362048329,0x3620813662041359,0x6204139196e92041,0x6201319665204319,0x904136965090413,0x920136620413896,0x50413396204d9136,0x6204791520479136,0x7620413765204199,0x2013620417552041,0x41a9365201366495,0x3629649201329620,0x2041b936201]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 6) (nx := s23_x_4) (decH s23_P_5 78 [0x3139491016190319,0x9019129029614649,0x8480290960100900,0x5202527906384834,0x759026959525252,0x139370741036907]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 28 = s23_d_5.length := by decide +kernel
def s23_P_6 : List (List Nat) := [[0,1,2,3,8,9,20,21,4,14,16,18,19,28,15,17],[22,25,26,27,30,32,33,34,35,36,38,40,47,48,50,51],[29,31,37,39,41,42,43,44,45,46,49,52]]
def s23_d_6 : List (List Nat) := decS s23_W 10 [0x6204131962048136,0x6204133960920413,0x9652041362041c93,0x3520413696204132,0x20136549201]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 28) (nx := s23_x_5) (decH s23_P_6 194 [0x91090a9990989020,0xa259202009b907a4,0x59e90d92c902018,0x9a4920af9190189,0x102aa1010190191a,0x12a6901c90690130,0x3202292020caba10,0x9991292121202292,0xfaea49da02af954d,0x34a3a451212450b,0x920230201b245403,0xa5a39212392a9423,0x176131015102b126,0x1761217610a6716,0x9b90307905a3a179,0x836a4a18311a038e,3]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 10 = s23_d_6.length := by decide +kernel
def s23_P_7 : List (List Nat) := [[0,3,12,13,25,26,27,28,29,30,31,32,33,34]]
def s23_d_7 : List (List Nat) := decS s23_W 1 [0x204135]
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 10) (nx := s23_x_6) (decH s23_P_7 27 [0x982310176032540,0x3204913901232919]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 12153786581742447744
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s24_B s19_B s19_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false),(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[0,3,2,4],false),(264913582878960,4,[0,1,3],false),(187647121205930,4,[1,2,3],false),(868082074056920076,3,[0,3,4],false),(723401728380766730,3,[1,4,3],false),(2459565876494606882,3,[2,4,3],false),(1085102592571150095,5,[0,1,3,4],false),(12297829382473034410,6,[2,1,4,3],false),(17361641481138401520,6,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(5,[]),(0,[]),(7,[]),(1,[]),(2,[]),(8,[]),(8,[(0,0,3)]),(8,[(0,1,2)]),(6,[]),(9,[(3,1,3)]),(9,[(1,2,3)]),(10,[(0,1,2)]),(9,[(1,1,3)]),(10,[(3,1,2)]),(9,[(3,1,3),(1,2,4)]),(10,[]),(10,[(1,1,2)]),(10,[(3,0,2)]),(10,[(0,0,2),(1,3,4)]),(9,[]),(9,[(3,0,3)]),(10,[(0,0,2)]),(10,[(3,1,2),(1,4,3)]),(9,[(3,0,3),(1,2,3)]),(10,[(0,0,2),(1,4,1)]),(10,[(2,1,2)]),(9,[(3,1,3),(1,2,3)]),(9,[(1,1,3),(1,2,3)]),(10,[(0,0,1)]),(10,[(2,0,2)]),(9,[(1,0,1)]),(10,[(1,0,1)]),(9,[(1,0,3)]),(9,[(1,1,3),(3,0,4)]),(10,[(2,0,1)]),(9,[(2,0,1)]),(10,[(0,0,1),(1,4,2)]),(10,[(0,0,1),(1,4,3)]),(10,[(0,1,2),(1,1,2)]),(9,[(1,1,3),(0,0,4)]),(10,[(2,1,2),(1,4,3)]),(9,[(1,0,3),(3,1,4)]),(9,[(1,0,3),(1,2,3)]),(9,[(1,0,3),(3,1,4),(1,2,3)]),(9,[(1,1,3),(3,0,4),(1,2,3)]),(9,[(0,0,3)]),(9,[(2,0,3)]),(10,[(0,0,1),(3,4,2)]),(10,[(3,0,1)]),(10,[(1,0,2)]),(10,[(0,0,2),(3,4,1)]),(9,[(3,0,3),(1,4,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[7,10,11,13,14,15,17,19,21,23,27,29,31],[0,1,2,3,4,5,6,8,9,12,16,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,32,64,256,512,4096,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 54 54 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0x3300330033003300,0xa0a0a0a0a0a0a0a0,0xff000000ff00,0xffffff00ffffff00,0xcc00cc00cc00cc00,0xcccc0000cccc,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xffff3300ffff3300,0xaaaa0000aaaa0000,0xffffaa00ffffaa00],[0xcc00cc00cc00cc,0xffffccccffffcccc,0xa0a0a0a0a0a0a0a,0x8888888888888888,0xaa00aa00aa00aa,0x55ff000055ff0000,0xf0c0f0c0f0c0f0c0,0xaaaa0000aaaa,0x3030303030303030,0x30f030f030f030f0,0x2222222222222222,0xccff0000ccff0000,0xff003300ff003300,0x5f005f005f005f00,0x88aa88aa88aa88aa,0xffffcc00ffffcc00],[0x33cc33cc33cc33cc,0xaaaaaa00aaaaaa00,0xffff00ccffff00cc,0xaa88aa88aa88aa88,0xffa0ffa0ffa0ffa0,0xffcc0000ffcc,0xff000000ff0000,0xaaaa00aaaaaa00aa,0xff000000ff000000,0xc0c0c0c0c0c0c0c0,0xecececececececec,0xf000f000f000f000,0xff00cc00ff00cc00,0xcccc0000cccc0000,0xeecceecceecceecc,0xffffa0a0ffffa0a0],[0xff00cc00ff00cc,0x2200220022002200,0x3300ff003300ff00,0xaaaa8888aaaa8888,0xcccc00cccccc00cc,0xf000f000f000f0,0x3300ffcc3300ffcc,0x3320332033203320,0xccffcc00ccffcc00,0xcc000000cc00,0xf0f00000f0f0,0x7700770077007700,0xaaaa2222aaaa2222,0xccccffccccccffcc,0xeca0eca0eca0eca0,0xff00ffccff00ffcc],[0xf00ff000f00ff00,0x3333330033333300,0x44cc44cc44cc44cc,0x8800880088008800,0xcccccc00cccccc00,0xcceecceecceeccee,0xcf00cf00cf00cf00,0xfcfcccccfcfccccc,0xffff3030ffff3030,0xffff8888ffff8888,0x330000003300,0xaa000000aa00,0xa2a0a2a0a2a0a2a,0x22aa22aa22aa22aa,0x5f4c5f4c5f4c5f4c,0xaaaa2200aaaa2200],[0xaaaaaa88aaaaaa88,0xcc80cc80cc80cc80,0xe0c0e0c0e0c0e0c0,0xfcf0fcf0fcf0fcf0,0xffaaff00ffaaff00,0xffffc0c0ffffc0c0,0xf0c0f0c0f0c0f0c,0x3333000033330000,0x4c4c4c4c4c4c4c4c,0xcc00cccccc00cccc,0xcc44cc44cc44cc44,0xccffccccccffcccc,0xf5c4f5c4f5c4f5c4,0xff30ff30ff30ff30,0xffcc00ccffcc00cc,0xffccff00ffccff00],[0xfff0ff00fff0ff00,0xffff2222ffff2222,0x5f0000005f00,0xccee0000ccee,0xecec0000ecec,0xffa00000ffa0,0xcccccc00cccccc,0x33ff00cc33ff00cc,0x3f003f003f003f00,0x4ccc4ccc4ccc4ccc,0x50f050f050f050f0,0x5500ff005500ff00,0x70f070f070f070f0,0x8a8a8a8a8a8a8a8a,0xa000a000a000a000,0xa0a0ececa0a0ecec],[0xa0a0ffa0a0a0ffa0,0xaaaa22aaaaaa22aa,0xccfcccfcccfcccfc,0xeccceccceccceccc,0xf0f00000f0f00000,0xfcccfcccfcccfccc,0xff00a000ff00a000,0xff88ff88ff88ff88,0xffc0ffc0ffc0ffc0,0xffff2200ffff2200,0xffff8800ffff8800,0xfffff000fffff000,0xaa000000aa,0x222200002222,0x888800008888,0x88aa000088aa],[0x22002200220022,0xaaccee00aaccee,0xffff0000ffff00,0x30c030c030c030c,0xaaa0aaa0aaa0aaa,0xc0ccccc0c0ccccc,0x2a2a2a2a2a2a2a2a,0x33ff000033ff0000,0x33ff330033ff3300,0x4444cccc4444cccc,0x5f5f5f005f5f5f00,0xa0eca0eca0eca0ec,0xa8aaa0a0a8aaa0a0,0xaa00eeccaa00eecc,0xaa22aa22aa22aa22,0xaaaa0022aaaa0022],[0xaaaa0088aaaa0088,0xaaaa8800aaaa8800,0xaaaaff00aaaaff00,0xbbaa3300bbaa3300,0xdd00dd00dd00dd00,0xec00ec00ec00ec00,0xeeeecccceeeecccc,0xf000f0f0f000f0f0,0xfc00cc00fc00cc00,0xfcfff0f0fcfff0f0,0xff33ff00ff33ff00,0xffcc0000ffcc0000,0xffcc3300ffcc3300,0xffccccccffcccccc,0xffff00aaffff00aa,0xffff00f0ffff00f0],[0xffff5f00ffff5f00,0xffffffccffffffcc,0xcc000000cc,0xaaa00000aaa,0x22aa000022aa,0x2a2a00002a2a,0x3f0000003f00,0x44cc000044cc,0x50f0000050f0,0x770000007700,0x8a8a00008a8a,0xaa0a0000aa0a,0xaa220000aa22,0xaa880000aa88,0xccfc0000ccfc,0xcf000000cf00],[0xeecc0000eecc,0xf0000000f000,0xfccc0000fccc,0xff220000ff22,0xff300000ff30,0xff880000ff88,0xffc00000ffc0,0x88008800880088,0xaa22aa00aa22aa,0xaa88aa00aa88aa,0xccffcc00ccffcc,0xec00ec00ec00ec,0xf0ccfc00f0ccfc,0xfc00cc00fc00cc,0xff00a000ff00a0,0xffcc0000ffcc00],[0xffcccc00ffcccc,0xa080a080a080a08,0xa0a0a080a0a0a08,0xc00cc000c00cc00,0xc0c4ccc0c0c4ccc,0xccc0ccc0ccc0ccc,0x20aa20aa20aa20aa,0x2a002a002a002a00,0x303030f0303030f0,0x303070f0303070f0,0x3030f0f03030f0f0,0x3030ff303030ff30,0x30b030b030b030b0,0x30ba30ba30ba30ba,0x30c030c030c030c0,0x3333220033332200],[0x3333cccc3333cccc,0x3333ff003333ff00,0x3f3f3f003f3f3f00,0x5500770055007700,0x5544ffcc5544ffcc,0x55ff44cc55ff44cc,0x5f005f4c5f005f4c,0x66cc66cc66cc66cc,0x7070707070707070,0x7777770077777700,0x77ff220077ff2200,0x77ff330077ff3300,0x80aa80aa80aa80aa,0x888888aa888888aa,0x8888aa888888aa88,0x8888ff888888ff88],[0x88a888a888a888a8,0x88f888f888f888f8,0x8a008a008a008a00,0x8a0a8a0a8a0a8a0a,0xa080a080a080a080,0xa888a888a888a888,0xaa002200aa002200,0xaa008800aa008800,0xaa00aa22aa00aa22,0xaa00aa88aa00aa88,0xaa0aaa0aaa0aaa0a,0xaa20aa20aa20aa20,0xaa80aa80aa80aa80,0xaaaa00a0aaaa00a0,0xaaaa2020aaaa2020,0xaaaa20aaaaaa20aa],[0xaaaa5f00aaaa5f00,0xaaaa8080aaaa8080,0xaaaa88aaaaaa88aa,0xaaaaa000aaaaa000,0xaaaaa0a0aaaaa0a0,0xaaee00ccaaee00cc,0xba30ba30ba30ba30,0xbb003300bb003300,0xbb88bb88bb88bb88,0xc0c0ffc0c0c0ffc0,0xc0cc00ccc0cc00cc,0xc0eac0eac0eac0ea,0xcc00ff00cc00ff00,0xcc0ccc0ccc0ccc0c,0xccc0cc00ccc0cc00,0xcccc33cccccc33cc],[0xcccc8800cccc8800,0xccff8800ccff8800,0xce0ace0ace0ace0a,0xcfcfcf00cfcfcf00,0xddff8800ddff8800,0xeac0eac0eac0eac0,0xee00cc00ee00cc00,0xeeaacc00eeaacc00,0xf000f0c0f000f0c0,0xf000fcccf000fccc,0xf030f030f030f030,0xf050f050f050f050,0xf080f080f080f080,0xf0f000f0f0f000f0,0xf0f03030f0f03030,0xf0f030f0f0f030f0],[0xf0f0a000f0f0a000,0xf0f0e0c0f0f0e0c0,0xf0f0f000f0f0f000,0xf0fc00ccf0fc00cc,0xf5ffa000f5ffa000,0xf888f888f888f888,0xfc30fc30fc30fc30,0xfcc0fcc0fcc0fcc0,0xfcf0cc00fcf0cc00,0xfcfcecccfcfceccc,0xff002200ff002200,0xff003000ff003000,0xff007700ff007700,0xff008800ff008800,0xff00c000ff00c000,0xff00dd00ff00dd00],[0xff22ff22ff22ff22,0xff330000ff330000,0xff33cc00ff33cc00,0xff55cc44ff55cc44,0xffaa3300ffaa3300,0xffff0022ffff0022,0xffff0088ffff0088,0xffff2a00ffff2a00,0xffff3f00ffff3f00,0xffff44ccffff44cc,0xffff7700ffff7700,0xffff88aaffff88aa,0xffff8a00ffff8a00,0xffffa000ffffa000,0xffffaa80ffffaa80,0xffffaa88ffffaa88],[0xffffcc44ffffcc44,0xffffcf00ffffcf00,0xffffdd00ffffdd00,0xffffeeccffffeecc,0xffffffa0ffffffa0]]
def s24_P_3 : List (List Nat) := [[45,46]]
def s24_d_3 : List (List Nat) := decS s24_W 9 [0x74127ad64596eb74,0x194415cab425950d,0xc9490d090c94865a,0xdb4491234d4d9090,0x3fb0]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_3 2 [0x10]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 9 = s24_d_3.length := by decide +kernel
def s24_P_4 : List (List Nat) := [[58,54,56,59,0,57,61,62,1,9,25,28,29,44,45,46],[55,60]]
def s24_d_4_0 : List (List Nat) := decS s24_W 40 [0x800d30558302c195,0x130a95491360da95,0x8b195138aa919549,0xeb75881d3055830,0x6b1d511b59619543,0x4a5411b3c651259,0xb54180d59654180d,0xd5ba25967541596e,0x758406eb512596c1,0xa654ba28a65406eb,0xa51259691d54ba2e,0xa525964a7586b204,0x6542ea64a5428a64,0x56b128a651d2d259,0x4125950d5415c259,0x12596ca539259675,0x412a4d659a125965,0x1596519549125965,0x125962d652596575,0x25972d6513a25965,0x1294d6751]
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 9) (nx := s24_x_3) (decH s24_P_4 12 [0x4239219791591491,0x29]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := decS s24_W 40 [0x89415c0543915c05,0x541067a541284d65,0x5842050d54109ab6,0x541264d6542050d7,0x54165a19541274d6,0xd654265a7584265a,0x55491260d6541260,0xd8d58065195413c6,0xa675128a61954120,0xa9954131d0905128,0xd9954131d0554107,0x1954912099541270,0xd5132c940d580599,0x12032dc956912032,0x132019d54130e8d5,0x9190d20513bbd205,0xd20c9535b090c956,0xd05490d090295190,0x513a2d0c956913a2,0x30c902d56913002d,0x1bcd32051]
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 9) (nx := s24_x_3) (decH s24_P_4 12 [0x33300082695509]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_2 : List (List Nat) := decS s24_W 40 [0x941d3205693207b5,0x91200a5693dc2056,0x38bd205691d92056,0x3270d56912008d51,0xd3056918cd205691,0xa569130b7d56910d,0x5393090c95120c90,0x5132029d51d920c9,0x53ed13205edd1320,0x309ab2954d909029,0x3cc0195832044d54,0xd305195832083d58,0x13205b0d3a3205b0,0x132053259aa75bdd,0x26ad5c0d305755ed,0xd07a58fc3055413,0xa0a541ecd090541a,0x67d583051954107,0x58d54207aa3d5132,0xd54107aa3d54107a,0x4fad909054109030]
set_option maxHeartbeats 0 in
theorem s24_l_4_2 : LevelN true s24_T 4 s24_d_4_2 := levelStep_fast (nl := 9) (nx := s24_x_3) (decH s24_P_4 1 [0x89]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_3 : List (List Nat) := decS s24_W 27 [0x3fb0195130f3d195,0x530d5412aa30d51,0xd9209b54d9057541,0x835d32058320db54,0x70d97d5451dd9205,0xa07a5491307a5412,0x209b58305a195132,0xfb20549130db5493,0xbb054961d3205493,0x2d5491301d054913,0x549105d205491328,0x830db19512a234d5,0x53fb05195830db55,0x4136bd0583fb019]
set_option maxHeartbeats 0 in
theorem s24_l_4_3 : LevelN true s24_T 4 s24_d_4_3 := levelStep_fast (nl := 9) (nx := s24_x_3) (decH s24_P_4 6 [0x774660]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (((s24_d_4_0 ++ s24_d_4_1) ++ s24_d_4_2) ++ s24_d_4_3)
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append (LevelN_append (LevelN_append s24_l_4_0 s24_l_4_1) s24_l_4_2) s24_l_4_3)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 147 = s24_d_4.length := by decide +kernel
def s24_P_5 : List (List Nat) := [[0,2,1,4,3,9,167,6,8,16,5,10,20,24,25,26],[187,59,28,74,83,88,89,109,112,118,178,191,29,54,55,58],[60,62,65,68,75,76,84,85,87,91,97,98,103,104,105,108],[111,114,115,117,119,126,134,146,151,152,154,156,159,161,163,168],[173,174,175,176,177,180,181,186,12,18,19,33,43,53,56,57],[61,63,64,66,67,69,70,71,72,73,77,78,79,80,81,82],[86,90,92,93,94,95,96,99,100,101,102,106,107,113,116,120],[121,122,123,124,125,127,128,129,130,131,132,135,136,137,138,145],[147,153,155,157,158,164,165,166,172,179,182,184,185,188,189,190],[192,196,197,198,199,200,13,35,41,44,110,133,139,140,141,142],[143,144,148,149,150,160,162,169,170,171,183,193,194,195]]
def s24_d_5_0 : List (List Nat) := decS s24_W 40 [0x3d1320513d413206,0xd20a96894130ac61,0x6d64e2d32076413c,0x6ddd41320641320c,0x132006d61ed41320,0x2c1968941302c64,0x2c76843202c6413,0x5600d4130906432,0x6800d1320600d413,0x13dd3206414dd320,0x130a964130553d64,0xa9641d920a966a4,0x56413fad05649132,0x494130a9649130a9,0x30a910d649130a95,0xa956132a0a95641,0x30a96430a9576843,0x196413a30a96413b,0x641ccd32068130a9,0x392d0a964132089d,0x8aa964132009d641,0x9d64130a98c64132,0x413206]
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 20 [0x917195a5a4a4a03,0x6a16a4a60d25a50d,0x260d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := decS s24_W 40 [0x3d1320503d413206,0x3208b641308b1960,0x20a6d643208b7684,0x3d76cdd413206413,0x689413b4d0643207,0x1d4130569ed41320,0xdd3206881d132068,0x43d6416dd3206411,0x66a41301a6413090,0x491301a54941301a,0x43051a76843051a6,0x3a301a6413b301a6,0xea1a681301a19641,0x1964131b07964132,0x6413c4d2064131b0,0x41380d0541320b1d,0x64ba320764130eb5,0x5d41320641320c1d,0x3204a64132091d67,0xb1320643204a7684,0x5c20641d2d320686,0x4132024d6413]
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 29 [0x977a7a089892091,0x430d14349519897a,0x353802070d70d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := decS s24_W 40 [0x1323c664132062d6,0x328a664132014d64,0x2ea664132072d641,0xb2064ba11b206413,0x96411b259666b411,0x411b06196411b067,0x20627d641c4d2066,0xaf0d641206b1d641,0x6412596f0d641204,0xba1259664ba1204a,0xd0654ba180d0664,0x6eb54ba106eb6418,0x2067684ba2066410,0xc1d6bed4120664ba,0xd675d41206641206,0x6b41204a64120691,0x42064a64125964a6,0xb12596542064a768,0x120666b412bad666,0x57d641d2d206686b,0x6641209596641206,0x4125967964391259]
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 98 [0xd3120d3102040202,0x8a90d5180d08a820,0xda0d9a3180d0253,0x39a53519ac0d0aab,0xe0dd0db0d30d1a0d,0xaa01d8d0df0d05d8,0xd040dc0d02130e0d,0x10da90ba10da9040,0x9ca21d211d59baca,0x1d841dba0a931d32,0xda0b961d83851d23,0xea]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := decS s24_W 40 [0x1259619541259656,0x5415c20661259675,0x666a412066415c20,0x8941090664391090,0x84392066412050d5,0x41206ca643920676,0xa412066412024d66,0x41265a5410657969,0x6491206549412066,0x7684206564106519,0x2066412ab6542065,0x2d66412067b6413b,0x20664123c6541206,0x6196413a206646c1,0xa664120614d68120,0x6764128a6584128,0xa676412072d66812,0xbd205412ea65412e,0x9966a4120996419,0x8941090996439109]
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 122 [0x30381dd9c9fa071d,0xa1da991dc9308a0b,0x353d9b9caaa03fc0,0x1dd1dc1db1d3551d,0xd61de4d2bc1d1b5b,0xb9f1d33ae1df1de1,0xb1211b12deada02d,0x109122d09fa5b4b3,0x4be9c923b6b32d09,0x212b01d95b2e999,0x315d16b30390d81d,0xd0f920e97b1210b,0x9f97b2fc241d11df,0xd2921d01d0291d0f,0x8b42]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_4 : List (List Nat) := decS s24_W 40 [0x31d205439131d206,0x2099643910599641,0x9964392099768439,0x412099ca685d4120,0x5997969a4120996,0x2099649120599641,0x10d6491209954941,0x612a205996412099,0x1059919689410599,0x2059976842059964,0x997b6413b209964,0x99646c120996412,0x96812099196413a2,0x68120997641208c9,0x13229b96414c2099,0x9b9613229c9b9669,0x643229b976432092,0x2932d641322940d,0xac613d1320296412,0x6691320ac64135b0,0x9135b2061320acc9,0x90296135b20c966,0x4190d20296435b]
set_option maxHeartbeats 0 in
theorem s24_l_5_4 : LevelN true s24_T 5 s24_d_5_4 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 50 [0x90309b9b42d2909b,0x90a0a009108b52d2,0x62dbb2ab0aabab32,0xd9962d396982d72d,0x39b2d72d0bba2d92,0x2dd2dcb20c2dcb59,0xd2dc2db]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_5 : List (List Nat) := decS s24_W 40 [0x32076d64135b0906,0x5b20768435b20641,0x202964132295a643,0xb641309c8b603d13,0x1320c98b66913208,0x20c99c66913209c6,0x9c560ed41320613,0x296413229b3d6413,0x1302902d6413a2d0,0x52d64ed13202964,0x6132052dc9669132,0xc912d669132012d,0x97669132020d6132,0x6932090296693202,0x9132066932029796,0x1c6691320196896,0xb066913207669132,0x6691320f96691320,0x9391320669132090,0x1320566913207966,0x3206691327bd0669,0x691320e5d6aed691,0x32b20669132068d6,0x691]
set_option maxHeartbeats 0 in
theorem s24_l_5_5 : LevelN true s24_T 5 s24_d_5_5 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 48 [0x2da2d82d20303569,0x3d03df2de2d29699,0x25d05903de2d0391,0x20719db3a213df2d,0x5953d43d3933d23d,0x5d55d99245d3935d,0xdb59396]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_6 : List (List Nat) := decS s24_W 40 [0x37cd206691320cb6,0x296691320f5d6691,0x4132ea20d64132ea,0x9c97963209029c96,0xc96132090c963202,0x61320c9796391320,0x413cbd2061320c95,0x32dad0641320e7d6,0x202964132099d641,0x9643dc20296441d3,0x120290a64309029f,0x2029643930902964,0x9689430902966a43,0x9a432029641d9202,0x320e9d6491320296,0xab29641320c8d641,0x7b643b3202964132,0x64132044d6432029,0x3202919641320d9d,0x2ea2976832029768,0x1961320b9a1d643,0xd541320a1d6413cc,0x843cc2061320a1]
set_option maxHeartbeats 0 in
theorem s24_l_5_6 : LevelN true s24_T 5 s24_d_5_6 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 52 [0xd0bbcb259285d75d,0xd29395d73debeb63,0x3d2923d0b5d290a5,0x53d0cfbeb63d43d3,0x1db20c42192fb73d,0x1c8983d2783d3030,0x21c09]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_7 : List (List Nat) := decS s24_W 40 [0x2038db9643cc2076,0xd0f967ed41320641,0x68941311d0641311,0x322bd0613201933d,0x20b964132048d641,0x9643090f9b9643dc,0x6a4320b9641200ab,0x320b968943090b96,0x3206491320b969a4,0xd643b320b964add1,0x41323cb964132083,0xd4d09068320b9196,0xad06413dbd206413,0x56413004d564132e,0xd13201964b0d320,0x22d5643932022d6b,0xd6413ebd2064320,0x4120590a64132594,0x3259aa641320b8d6,0x597641d92059641,0xd06132059ca63932,0x69a13205964132ca,0x913205964132a4d0,4]
set_option maxHeartbeats 0 in
theorem s24_l_5_7 : LevelN true s24_T 5 s24_d_5_7 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 34 [0x293d393d72970692,0x32cb3da3d2c0701c,0xda03cb93a3c84838,0xfa0971dea]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_8 : List (List Nat) := decS s24_W 40 [0x2059576130595196,0x94d07613a3205963,0x16d641320c5d6132,0xd6fc1320e9641320,0x41200ae9641320b5,0xd920e964132046d6,0xcae96393207e9641,0xe964132036d61320,0x64132063d69a1320,0x30519e96491320e9,0xa320e9632057e961,0x26d641320a5d613,0x9665d1320e964132,0x41305d3d6132ea7e,0x2d30905413203ad6,0xd6d64f2d320764f,0x2064132039d64132,0x641320d5d6fdd413,0x320f1d7684320f1d,0x130906413208ad64,0x76c0d413056c0d4,0x6415dd3206c0d132,0x8430b05]
set_option maxHeartbeats 0 in
theorem s24_l_5_8 : LevelN true s24_T 5 s24_d_5_8 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 21 [0xba3db3dd999c92c0,0x829430c5d120a1d0,0x4c4c]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_9 : List (List Nat) := decS s24_W 40 [0x132098d6430b0576,0x9042d641320bd064,0xad6413042d564130,0x6441d32076413202,0x1320d7d641320b6d,0x2066d68ed4132064,0xc2076843dc206413,0x906413205ad643d,0x206fc413056fc413,0x6412dd32068fc13,0x84305f9641dcd309,0x13abd2064305f976,0x2028d6413bc0f964,0x90689413040d6413,0x69a4132069a4130,0x1a0d09066a41a0d2,0xa68941a0d0906439,0x120e3d0a66a41200,0x900a643910900a64,0xa64120a9d589410,0x76841200a641fa20,0x641200ada641200a,0x49132090]
set_option maxHeartbeats 0 in
theorem s24_l_5_9 : LevelN true s24_T 5 s24_d_5_9 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 31 [0xc5c408d5d290154c,0x3dc3d019085c0585,0x9191d4d10e3d519d,0x14]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_10 : List (List Nat) := decS s24_W 40 [0xa432056132a20906,0x4913205494132066,0x6843205641305196,0x6894130906432057,0xa43932064132084d,0x1320766a1fa32066,0x3282d5413b32066a,0x413206413a320641,0xda0c6813200c66a,0x20906413207a6132,0x90aa643207a541d9,0x7a54130907a64130,0x90641d909054130,0x6413090ca6439fa3,0x13090ab641320e1d,0xe1d6413090e1d64,0x19646c3090589413,0x13090da196813090,0x2d3090649dd13206,0x90641fcd320641c,0x6471d32090641ec3,0x4320907c]
set_option maxHeartbeats 0 in
theorem s24_l_5_10 : LevelN true s24_T 5 s24_d_5_10 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 56 [0x76cd1d3660091910,0x53e5d100d0126c72,0x1b06df5de3dc3d54,0x7c575d3d4fbf3d8b,0x19c8c60430c2b7c4,0x1010105]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_11 : List (List Nat) := decS s24_W 40 [0x20f3d6445d130906,0xb2064134c0906413,0x641321d0906413f,0x4130aa5641e4d209,0xaad0d641d920aa6,0x7d64120aab9d6412,0x6ed4132064120aa8,0x4320aa7684320aa6,0x41d90559a4393206,0x41305ca643930576,0x1320db64393209b6,0x324b0641d924b064,0x196435d13206839,0xd683932019641d92,0x39d9207643912030,0x20ca6425d1d92064,0x9206412030d541d9,0xd7641d9207641fad,0x120d0dca643920d0,0x32017d6439320764,0xd132064393bc0541,0x3206451d32076451,0x43951d]
set_option maxHeartbeats 0 in
theorem s24_l_5_11 : LevelN true s24_T 5 s24_d_5_11 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 63 [0xc691010109c48c70,0xc1413c0301ac691a,0xcc1901004d1a1a4b,0xdc7dc0cc04d4100d,0x401a14dbcacf4d06,0xd430401a7cbcf3d1,0x14]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_12 : List (List Nat) := decS s24_W 40 [0x132070d641320ca6,0x32064d6413270d54,0x74d6413054d5641,0x30569a4320564132,0x7964913207969a41,0x9641307a56132a20,0x132a057964913057,0x1acd320643057976,0x7c79641ec307964,0x5a64913205a6432,0xa62ed413206132a2,0x41305a1968941305,0x43205a76843205a6,0x130519649132a206,0x3205768493205649,0x60d64932050c649,0x196491324b064132,0x6491fa3206491320,0x6491320768491320,0x132060d6491320da,0x320649132063d649,0x4913200c64913a]
set_option maxHeartbeats 0 in
theorem s24_l_5_12 : LevelN true s24_T 5 s24_d_5_12 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 53 [0x2d02d1416d52d101,0x4d24d134d24d4191,0x15bec4bec3b21093,0x9654d644d0791490,0x7964d14922d09797,0x932d50d14974d2a,0x1492a26d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_13 : List (List Nat) := decS s24_W 40 [0x2a05196413209ad6,0x2a205643209b5613,0x2a205632a2057683,0x5632a209b56105d,0x568324b056461d32,0x76889430564130ab,0x9683205196894305,0x64130db564130db1,0x68130519641303c5,0x9683051958430519,0x61305da196430571,0x6832057641305d1d,0x6843fb20643fb205,0x6434c0576413bb05,0x41301d05643bb057,0x813209b681320196,0x6132078d583209b5,0x132088d61324b07b,0x7b19641320a8d68,0x320689413bc06132,0x89413bb06843b]
set_option maxHeartbeats 0 in
theorem s24_l_5_13 : LevelN true s24_T 5 s24_d_5_13 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 48 [0x4d7946d36d607961,0x984d019cc6016dc6,0x84d09c6b94d144d1,0xae9b4da4dec8994d,0xb4da4d54d468c60,0x206774d2a]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_14 : List (List Nat) := decS s24_W 40 [0x43207b7643b32076,0x320f9d641320f6d6,0x19641fbd2019641,0x76413200ad686c32,0x683a32019646c320,0x3a320da64132007d,0x43a3206813a32061,0x132019643a320768,0x1964130cd20615d,0x23d132019641c2d3,0x92d01964132037d6,0xa19641308c196413,0x96813bc019613208,0x4134c019681308c1,0x1d0195132077d196,0x96d641320c9d6132,0x7641320aad641320,0x4132079d623d1320,0x3204ad64132056d6,0x4d30641f4d320641,0x641ec3047d641ecf,0x7ca7d6471d325bd0,0x4321bd07c64320]
set_option maxHeartbeats 0 in
theorem s24_l_5_14 : LevelN true s24_T 5 s24_d_5_14 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 25 [0x7b6a16c760301607,0x101010812660]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_15 : List (List Nat) := decS s24_W 13 [0x32093d581320d1d6,0x120f7d613208a761,0x2bb064132049d684,0x2076413282d76813,0xd64134c00c6416cd,0x13bb010d64132059,0x93d76132bb0da64,0x132]
set_option maxHeartbeats 0 in
theorem s24_l_5_15 : LevelN true s24_T 5 s24_d_5_15 := levelStep_fast (nl := 147) (nx := s24_x_4) (decH s24_P_5 7 [0x2ac4dc4d04f92]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (((((((((((((((s24_d_5_0 ++ s24_d_5_1) ++ s24_d_5_2) ++ s24_d_5_3) ++ s24_d_5_4) ++ s24_d_5_5) ++ s24_d_5_6) ++ s24_d_5_7) ++ s24_d_5_8) ++ s24_d_5_9) ++ s24_d_5_10) ++ s24_d_5_11) ++ s24_d_5_12) ++ s24_d_5_13) ++ s24_d_5_14) ++ s24_d_5_15)
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s24_l_5_0 s24_l_5_1) s24_l_5_2) s24_l_5_3) s24_l_5_4) s24_l_5_5) s24_l_5_6) s24_l_5_7) s24_l_5_8) s24_l_5_9) s24_l_5_10) s24_l_5_11) s24_l_5_12) s24_l_5_13) s24_l_5_14) s24_l_5_15)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 613 = s24_d_5.length := by decide +kernel
def s24_P_6 : List (List Nat) := [[2,0,4,1,3,5,6,7,11,9,10,8,13,14,15,12],[18,22,19,23,458,459,461,528,27,24,470,30,31,440,456,457],[460,466,468,469,534,603,20,32,206,216,238,242,243,327,510,565],[567,576,596,16,34,39,42,56,72,80,96,97,98,101,108,150],[219,226,275,298,339,471,558,36,51,62,82,83,86,112,113,116],[127,158,161,171,172,173,174,175,176,180,181,183,184,188,192,193],[194,202,212,213,217,218,222,228,229,230,231,236,240,241,244,258],[267,282,297,306,308,311,313,315,319,325,326,343,346,353,368,374],[375,378,379,381,383,385,387,389,391,392,394,395,405,413,414,424],[433,434,439,453,454,455,465,479,486,487,498,500,508,509,511,512],[515,518,547,559,560,564,568,569,575,577,581,582,584,585,586,590],[591,592,593,594,602,604,605,610,614,624,627,640,644,656,659,17],[33,38,40,49,52,58,63,64,65,66,67,68,69,73,74,75],[77,78,79,81,84,85,89,91,92,102,104,105,109,110,111,114],[115,117,118,119,124,128,129,130,135,137,139,140,141,142,143,144],[148,149,151,156,157,162,163,164,165,166,168,179,185,187,189,190],[191,195,196,197,199,200,201,204,205,208,209,211,220,221,223,224],[225,227,232,233,234,235,237,239,247,248,249,250,251,252,254,256],[257,260,261,262,263,264,266,271,272,273,274,276,277,278,279,280],[281,283,284,285,286,287,288,293,294,299,300,301,302,303,304,309],[310,312,314,316,317,318,321,322,323,328,330,333,334,337,338,342],[344,345,347,348,350,352,354,357,358,359,360,361,363,364,366,367],[369,371,373,376,380,382,384,386,388,390,393,396,397,398,400,401],[406,407,409,410,411,417,418,420,425,426,428,429,430,436,438,441],[442,443,444,445,446,447,449,450,451,452,463,464,472,473,474,475],[477,478,480,481,482,485,488,489,491,492,493,494,495,496,497,499],[501,502,506,507,513,514,516,517,520,521,522,524,525,526,527,529],[530,531,538,540,541,542,543,545,546,549,550,551,552,554,555,556],[557,561,566,572,578,583,589,595,599,600,601,606,607,611,612,613],[615,619,621,622,625,626,628,630,631,633,634,635,636,637,638,654],[655,662,664,665,28,29,35,41,50,54,55,57,59,60,61,70],[71,76,87,88,90,93,94,95,99,100,103,106,107,120,121,122],[123,125,126,131,132,133,134,136,138,145,146,147,152,153,154,155],[159,160,167,169,170,177,178,182,186,198,203,207,210,214,215,245],[246,253,255,259,265,268,269,270,289,290,291,292,295,296,305,307],[320,324,329,331,332,335,336,340,341,349,351,355,356,362,365,370],[372,377,399,402,403,404,408,412,415,416,419,421,422,423,427,431],[432,435,437,448,462,467,476,483,484,490,503,504,505,519,523,532],[533,535,536,537,539,544,548,553,562,563,570,571,573,574,579,580],[587,588,597,598,608,609,616,617,618,620,623,629,632,639,641,642],[643,645,646,647,648,649,650,651,652,653,657,658,660,661,663,666]]
def s24_d_6_0 : List (List Nat) := decS s24_W 40 [0xa9f8d74132a91a6,0xa9741320ac64132,0x4e2d132064e2d132,0x20a92c741320e6d6,0x20a97413202c6413,0x600d41320600d413,0x320a9f974132053d,0x20a97413090a9641,0x5641320a95743913,0x8941320a974130a9,0x30a9196894130a96,0x9cb74132b20a9741,0x41320a91c741320a,0x320a977841320a97,0xd13206413208b641,0xd2064132073d647d,0xd681d413206413b4,0x4130901a64132043,0x941301a6413051a6,0x3201a741301a1968,0xb206413201a77841,0x20641320f0d64131,0x413204a64ba13]
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 416 [0x2827259251565356,0x2ae858eb231ae0ae,0x74087d404945492a,0x7d23ae41c7d41414,0x8085854234ae4208,0xd5800d5ae350a7d0,0x5308df7da7de7dd7,0xcb0cb3528d18d353,0x5300d46ae338dcb0,0xeafb5357ae450153,0x48d818d242092825,0x6368d492a58d8582,0x98d88d78d5498ae5,0x10d8fb28d40a8d0c,0x8d3d7deb1656320d,0x7d51353c8d5350cb,0xae059059ae030d3e,0xf7d40101059d8d5a,0x10d3e8dbae45338d,0xd0c00dcaef8d530d,0xdae0208020d08dc7,0x2423c2c1c0803eae,0x10490fae234cb203,0x24c4049010be4070,0xd211be202702109d,0x23422be329d12019,0x209205c303be4030,0x408080239d65c24,0xd859d49d020819d,0x9d36309d613650d4,0x2321c12379d26366,0xd2626329d42c360d,0xc3c689d262660d40,0xaa9d99d070ea50d4,0x77d5be01044be0e,0x202020202302077d,0x5047fcbbf9e02020,0xfcbb4fc7be406be4,0x50589998be41b9d4,0x978970d9be178999,0xd9dc9d79979909]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := decS s24_W 40 [0x132090676b413206,0x2061974132067974,0x2067784132067413,0x6f0d6411b2066413,0x64a64ba120664120,0x59656b4120664120,0x1206641209066412,0x2065641206796439,0x2061968941206641,0x4120676841206641,0x9120996412090996,0x599641209979643,0x9196894120996412,0x9768412099641209,0xc7413229b9641209,0x35b202974132029a,0x298b74135b20641,0xc641320299c74132,0x13202952d7413209,0x297413202912d74,0x6691320296694132,0x6941320]
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 558 [0xbee9d31705050713,0x39092bbe7370d4a,0x9d0f902cbe092039,0x10f9d302dbe0f929,0x91e9dc9d412a9d0,0x109109130ad1ebe4,0x91091ad370dfbe09,0xad070ea01d9db9d0,0x6ad5ad04adea3ad2,0x202022ce031ce0ce,0x20208ad27ad02020,0x9adbb6c6c72adbb7,0xce5ce0204ce3ce20,0x6c7ce80d3badaad6,0x9790d8ce37202897,0xdad89cad6c7ad78,0x3cad73ad37fadead,0xd02020367d9ce0bd,0x7bce90d80dace31b,0x9ad8ad4ad29167d1,0xc0db0da0d0bd1dad,0xecce239f0de0dd0d,0xbd20a0d2092720dc,0xe07049011d01d232,0xd21d201d0b0d49ec,0xd20202fce3bd0331,0x41dc0d25adf934b,0x37bd6bd0205bd808,0x1d51d41d0d0d8080,0x11d38bd030371d6,0x2020de03abd9bd03,0x6ad13dbdcbdbbd23,0xad181d351d2e0d32,0x31de80d031bdeada,0xd361d21dfbdebd69,0xd2de0fafa3020281,0x1fa32021cd0cd390,0x71d31df0d3fadbad,0x282393de239239fa,0x94979a1d91d212cd,0x80b91d2495de4de7,0x93cd7c1c1db1d20b,0x9d1d2f914cd2492f,0xcd5cd12490b85985,0xd1d0b288cd8c7cd6,0x313112d02df1de1d,0xd8c7c9cd12e1da1d,0xd2121ccdbcd212ac,0xd02db1d31322d1f1,0xd231b1b1dcd7c222,0x12dc1d3131b18cec,0x2d83b42b42d32d1b,0xd2fcd37de86dea95,0x3dd2dd26fcd1dd0d,0xdd049289a98de4dd,0xdd9de01204901075,0x8dd63ade62d27dd6,0xcddbdd8dd2add9dd,0x7d232bde32020b7d,0xddecde72da9ddd2b,0xfddedd29a93ede89,0x99c31ed0eda929a9,0x9dd2dd0dd32d2ed6,0x693690eddaeddbdd,0x6ed5ed34ed3ed32d,0xda0da07edda30505,0x9c382d693]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := decS s24_W 40 [0x3202920d76913205,0x29c964132020d641,0xb02971320c951320,0x74132029f9741320,0x2090296413209029,0x9797439132029743,0x7432029796413202,0x4132029741320295,0x297413202919789,0x4132029cb74132b2,0x32029741320291c7,0x297784320296841,0xb97432029764132,0x97413cc206413cc2,0x3211d06413211d0b,0xb974132cd20b9741,0x5d41320655d41320,0xb0b974132033d65,0x9741320f9b974132,0x32090b964132090b,0x205b97432079b964,0x1978941320b97413,0x132b20b9741320b9,0x41320b91c74]
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 328 [0xbedaed9edda8ed69,0xe1ee0eefdededced,0x694ee3eefedeed2e,0x10505ac39c6992d3,0x1dd42d3693699c30,0x1ed1fddcddadd3dd,0xfd2fd11fd0fd42d3,0x29a2d5ee25fd4fd3,0x6fdb2d6ee2928ed1,0x92c2d19ed29997fd,0x2d892fdaed5dd268,0x892b2d2d8fda92b5,0x9fd0fd3ed4dd2892,0xdd2d3fdbede2dc2d,0x9244fdced492a9af,0x8281fd4ed24bfd24,0xddedddd63cfd262d,0xd7ee6f2d35edeb5f,0x8ee2ffdefde2d3df,0x92913d236ed1c03d,0x9972d891eed29998,0x291291291fed9929,0x12c6dd4b43697ed1,0x82d92d4b3213d369,0x7dd3b34b200e4b3b,0x9ee34242432ed13c,0xaee03080210e0408,0xcee3a4230e20ebee,0xe21dee204270212,0x1050534341250e44,0xc343014504343410,0xee292099202eee4b,0x60e4992940e6294f,0x22b470e3a2b4823d,0x89433d23d80e2428,0xe63a0e2490e24242,0xfe4b0e33d0fe6450,0xd2bc310e2c0e3421,0x29129148943]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : List (List Nat) := decS s24_W 40 [0x1320b97784320b96,0x3d4d2064320b9764,0x132064132004d641,0x5974132022d64b0d,0x3913205974132090,0x595741320597974,0x9761320591964132,0x741320b0e9713205,0x2090e9741320f9e9,0xe974391320e97413,0x413205e974132079,0x2b20e97132019e96,0xe9641320cbe97413,0x641320d3d613207,0x41320f1d64f2d132,0x3090b06c0d413206,0x320b074130b05641,0x42d641320b077841,0x6441d1320641320,0x97fc413206413dc2,0x13090f964132090f,0x5f9641320f97974,0x41320f9197413]
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : LevelN true s24_T 6 s24_d_6_3 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 437 [0x3243d34341420e34,0x4c30e33b4233b434,0x2fe1636d0e163431,0x5133fe4515363646,0x401e3645f0e43e0e,0x21e11e3156534341,0x1a0d31e3d0e24fe1,0xb0d5fe4111e4241e,0xfe71e53d161e351e,0x1e167fec0d81e126,0x3dd0d21ef0ee0e69,0x1e121a1e21273d6,0x26938fe63d2e0d12,0x2173d53d3f0d1343,0xb1e12993d32983d3,0xb3d2c1e15c2a3d32,0xd32e1ec3d1d1e343,0x2e6fbe3d36f1ed3,0x2e2bc323204df3d3,0x912914d329f3d211,0x232e343422e24d32,0x42a2dec2104dc3d3,0xec742e27ec83d232,0xe42779249fe24797,0x2e47479479407952,0x590bfe2a2dafe416,0x2e59259734dcfe17,0xe7183ddfe21782e7,0xefeb2e17121a2e92,0x52e40923927134d4,0xe0503909020992e2,0xd44d590a2e405942,0x544dffe4072e454,0xe62e34d000f29101,0xa192a1954d1b2e82,0x693d19119419b2d2,0xa19d2ec2e2a19719,0x19100f46fdf97192,0xf41e2e4f945464,0x7fd397300f19b2d2,0xf1739639739460e,0x3ef2e73973964d40,0x3e193d3500fb1e10,0x4d4600f33e1623e1,0xfc2e09050f9716,0x923dc2d390913e47,0x5905390939093960,0x905900923e04d2e0,0x15184d74d05]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_4 : List (List Nat) := decS s24_W 40 [0x320f977841320f97,0x907964132040d641,0x906413207964130,0x41320900a741a0d2,0x41200a54120900a6,0x3209056413209057,0x4132090741320564,0x3200c66a4132066a,0x9074132090e3d741,0x4393209064391320,0x1320907439130906,0x196894130906894,0x4132090e0d741309,0x90cb74132b20907,0x7413b2d209074132,0xa32090741320901c,0x907784132090741f,0x74132090da741320,0x1320aa64391320aa,0x9130564393207964,0x1974391324b0743,0x54391d9206439132,0x439120d0d641d920]
set_option maxHeartbeats 0 in
theorem s24_l_6_4 : LevelN true s24_T 6 s24_d_6_4 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 432 [0xd800f429133ef2e4,0x64d900f291643e74,0x702184d03ee2e291,0xe52da3d212320212,0x4294d42092153e31,0x59273924214a2012,0x983e73e2392163e2,0x2020923920939093,0xf7c3eb3ea3e93e,0xe41e70e198fd505a,0xe3ed3e05050505c1,0x59b4da4d404ef3e,0x508026c4d2612625,0x7ac9b9040836a5a0,0x8dd9515c4d93e63e,0x80e9fd2cd2bd39d4,0x21c4d14ea3db00f2,0x2108ad4d24e10101,0x1aaa9a2721c00f23,0x4e0795a3e1d9aacc,0x14e54e023944e043,0x4e4d2d91d01d0202,0x74e4d00f6b3e73e6,0x194ee4d84e40997d,0xa1d11d53eeb5a4e0,0xe183e5cb4e33de2d,0x5409f00fe00f16c3,0x921d92c4e4209212,0x990d9d4e05df4d1b,0x59459095e4e0990,0x5e5f4e0105010f09,0x3e109010910115e0,0x1e4d525e24e158ad,0x154f4d35e1ac9e3e,0xed4d7af3e1545e16,0xc04e165e39515d55,0x75e25d0279005d4c,0x70110f490490285e,0x3d310f12490210f1,0x64e24951e449049b,0x235d10a5e95e25d,0xd5b445d25d0b0104,0xc5e5b5e65d407955,0xd1e5eb9d5e5075d1,0x40e9e75e410f0685,0x16e06ef5e49945d0,0x19afd510f719658d,0x84e44e7d1e61e194,0x26e7e5ec5e45d646,0xd9e085e707936e4,0x56e0146e404]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_5 : List (List Nat) := decS s24_W 40 [0x3932064391fa3207,0x3207643913207784,0x643925d13207439,0x391320ca785d4132,0x32054d641320ca64,0xd207974132090641,0x797439132064131c,0x69a4132069a41320,0xd13207974132095d,0x579641320579748d,0x797413057964320,0x1320e0d797894132,0x207974132b207974,0x41320791c7413b2d,0x20797741fa320797,0x5a6413205a57413,0x564941320574132,0x2054941320649132,0x574132010d64913,0x5132a20564132a2,0x5641324b057132a2,0x6413205197894130,0x4130519]
set_option maxHeartbeats 0 in
theorem s24_l_6_5 : LevelN true s24_T 6 s24_d_6_5 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 431 [0xd21d66ee9126ee4d,0xd75d4c9c9e495eb1,0x94141414176e4585,0x610f54136e5b86ee,0x4ca5ec1d31d4710f,0x6e1f5e5b7ac3d53d,0x810f7c0bae9406e4,0x9ba410704303910f,0x3b3d456e16e55d1e,0x3bd034301030a10f,0x455d94ee1e71e3cd,0xd3d232423297d202,0x21aa202702196e24,0x404904109d924209,0x5d94dba01e941070,0xe90ebfd4cd4bd143,0x94dd3d3b10ff1e81,0xdb3535b6ea6e35d,0xa4201243434db0db,0x45d6ec6e34e4a424,0xf42626a6e254e62,0x6e54b6e096e74ec1,0xd995d4d1d41df6ee,0xe1d10f479a4e6d4e,0x6e86e010117e4507,0x837e27e20895de96,0xde10f3820db08080,0x7e262d85bd0808e3,0xd61dc677e67e57e4,0xab05c987eb5db9a5,0xcd078d1dca4d027e,0x8df10fb5da5de6e5,0xeab91e6cd6bd49d8,0x16b0c5de3d020f02,0xb97e10100a00a010,0xd68d0159ae5dd5d7,0x7cd0a7bd0ab59d98,0x20f120fa0eabcfd0,0xa6bc5dc6ea4d02,0x20f7ba7e0a00a00a,0xa5a8a0420f30e5d3,0x59f5db9dc5a8c0c6,0x37e3b7e06d8bc90,0xf5d8cda8db4d6adc,0x13620f06d520ff6e,0x9c5dd5e13d6e6b4d,0x947e26d8b16d059b,0x6d36dc7ee1d0101d,0x6d6516b5b5eb9044,0x50d7efb820f720f5,0xda5d15157e1c0454,0x6df3d63df1d51df5,0xa6d96d86d76d6]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_6 : List (List Nat) := decS s24_W 40 [0x413205741fa32057,0x4132057784320568,0x413205da74320576,0x412018d541320196,0x61d3205461d13206,0x43209b5413209b64,0x1324b06891324b06,0x20ab68941320ab78,0x1968941320197413,0x7889413207891320,0x413b320789413207,0x3207b7413b320689,0x3c6413207b68941,0x74135cd201974132,0x6c1320646c132019,0xa3206413a3201974,0xd19689413206413,0x74132b201971320e,0x132019741320cb19,0x2071978132019684,0x32061320da196413,0x41323bd06415d1]
set_option maxHeartbeats 0 in
theorem s24_l_6_6 : LevelN true s24_T 6 s24_d_6_6 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 452 [0x17b7ae7e697e19a6,0xd167e2c9b66d455e,0x10da20f920f06db5,0xd44db9e02d61d40d,0x6d76d56d36d26d74,0xf7e65169b7a45458,0x5158b9b95d5b1d5d,0xb77e3cc99b18e08e,0x50d20db7e87e1e95,0xd54d04d73d12d71d,0x9b6d035e96d46d84,0x45153a6d1e5dc905,0x50531ca3b951359a,0x4513164516d45310,0x53c6d1564531316d,0xd53d6dc6d138b65d,0x8e636313d6d18b65,0x20fd6dc6dca338e2,0x10302031626d75db,0x8bd0303c20f4f2d0,0x20212c7eb4edfd3,0xaca458e48e36de6d,0xef6d46d4a6568e6a,0xd9bd69db8d64d978,0xb0eefdd20f3f2d9c,0x58e35aa301010505,0x20f34e6d68ad9f6d,0xabd34a401454304e,0xe6d38e404ffdacd,0x232403d2120278e4,0x51d7e23c0ebbdf9d,0x1688e1f20fb99a51,0x4e4534030fbcdcbd,0xe41414740404141c,0xda8e16bb95ba4198,0xf303dccddbd79dc8,0x10503012ea1e130,0xe307d06a5aa7e351,0x6d91607d17dc8eb8,0xe528e3563468a163,0x15e8e105230f03d8,0x509e0105330f0f8e,0x9e5176d5a45c8e41,0x1ab8ea8e88e1a311,0x81d60d30d6a7b6b6,0xd1bc29e43d13d22d,0x9e86d66d56d85df4,0x17d98e6ba5149e63,0xc31430f96dca559e,0x5d13ca127d607dc,0x314d8e3645643a6d,0x1361565]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_7 : List (List Nat) := decS s24_W 40 [0xc2d320641320b3d6,0x1320641320c7d641,0x7784132b20723d4,0x6413201ad64132b2,0x1324bd0641392d20,0x20cb7765d4132064,0xec30541ec3206413,0xc3d541320c3d641,0x3205471d13206413,0x7c5413207c6471d,0xd1d6445d13206432,0x3206413207641320,0x8a68413208a781fa,0x684132bc0741320,0x68413208c74132bc,0x4139cd207413208c,0x8132076841320778,0x20ea7741320720d7,0x70c741320ea6413,0x2064134c20774132,0x741320710d74134c,0x4132bb07]
set_option maxHeartbeats 0 in
theorem s24_l_6_7 : LevelN true s24_T 6 s24_d_6_7 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 394 [0x913a193a19019519,0x3a193a72d19714d1,0xe4e0190530f79019,0x1047907907907e8e,0x20202020202630f0,0x114d730f19172020,0x9141737d10505f8e,0x9a91901951937d12,0x919a9419724d1911,0x4059019830f0d8da,0x2930f01590509e0,0x7390202020202027,0x507124d3a30f22e1,0xe6f4e13171417050,0x30f13646b30f1307,0x5030505031d30f6c,0x405e313050513050,0x1304e30f13140450,0xf3117e015e315053,0x5e163131040f0f30,0x39a45153468a1362,0x934156569e3e7e51,0x379e43469e3417ae,0x50547d4694ebd69,0x4fbd0ade8d369301,0x1ac9140f147d29e3,0xa202127021239e46,0xc948e276e443e21a,0x240f3049e4517b4,0x4dcd0f8d36a5a054,0xbfa57d1a314119e0,0xac82d319b47d44b1,0x53ac32e00e0cd4ac,0xd1cd1ad89d301050,0x17d440f1340f3692,0x8e5689e1a589ed4d,0x5eecd030540f1e90,0xf6d5ba03040359e4,0xe957d99e599e6d5d,0x18e1]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_8 : List (List Nat) := decS s24_W 10 [0x320786d74132bb06,0x32064134cd207741,0x1d2061320da76841,0x1d0641321d054132,0x20541301d0541320,0x41e4d]
set_option maxHeartbeats 0 in
theorem s24_l_6_8 : LevelN true s24_T 6 s24_d_6_8 := levelStep_fast (nl := 613) (nx := s24_x_5) (decH s24_P_6 91 [0xef7e2124a1202012,0x912937d1a9e57d68,0x3414645ca3c94312,0x34a9ecc379e640f4,0x65127d36364615d1,0x127d36415d136364,0x13b6d45153645153,0x130465e1313b6d45]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := ((((((((s24_d_6_0 ++ s24_d_6_1) ++ s24_d_6_2) ++ s24_d_6_3) ++ s24_d_6_4) ++ s24_d_6_5) ++ s24_d_6_6) ++ s24_d_6_7) ++ s24_d_6_8)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s24_l_6_0 s24_l_6_1) s24_l_6_2) s24_l_6_3) s24_l_6_4) s24_l_6_5) s24_l_6_6) s24_l_6_7) s24_l_6_8)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 330 = s24_d_6.length := by decide +kernel
def s24_P_7 : List (List Nat) := [[0,7,2,1,4,17,3,21,18,5,14,15,37,13,27,36],[47,6,11,23,30,31,48,54,122,217,223,224,247,248,310,311],[364,365,56,59,64,78,80,83,136,163,228,259,268,286,12,65],[66,67,68,69,70,71,72,73,74,75,76,77,84,85,86,87],[88,89,95,96,97,98,99,105,106,107,108,109,110,111,112,113],[114,115,116,117,118,119,120,121,139,140,141,142,143,144,145,146],[147,148,149,150,151,152,153,154,155,164,165,166,167,168,169,170],[171,172,173,174,175,176,181,182,183,184,185,186,187,188,189,190],[191,192,193,194,195,196,201,202,203,204,209,210,211,212,213,214],[215,218,225,230,231,232,233,234,235,236,237,238,239,240,241,242],[243,244,249,250,254,255,256,257,263,265,270,271,272,273,274,275],[276,277,278,279,290,291,292,293,294,295,296,297,298,299,300,306],[307,312,313,324,325,326,327,328,329,330,331,338,339,344,355,356],[377,378,55,57,58,60,61,62,63,79,81,82,90,91,92,93],[94,100,101,102,103,104,123,124,125,126,127,128,129,130,131,132],[133,134,135,137,138,156,157,158,159,160,161,162,177,178,179,180],[197,198,199,200,205,206,207,208,216,219,220,221,222,226,227,229],[245,246,251,252,253,258,260,261,262,264,266,267,269,280,281,282],[283,284,285,287,288,289,301,302,303,304,305,308,309,314,315,316],[317,318,319,320,321,322,323,332,333,334,335,336,337,340,341,342],[343,345,346,347,348,349,350,351,352,353,354,357,358,359,360,361],[362,363,366,367,368,369,370,371,372,373,374,375,376,379,380,381],[382,383]]
def s24_d_7 : List (List Nat) := decS s24_W 27 [0x413201a641320a96,0x9954120654132066,0xb96413202964120,0xe96413205964132,0xf9641320b064132,0x3206413209064132,0x2056413207964391,0x1320641324b06413,0xe0d641320196894,0xcb64132b2064132,0x1c6413b2d2064132,0x20641fa320641320,0x20da641320768413,0x413]
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 330) (nx := s24_x_6) (decH s24_P_7 1021 [0x9a09198db9109e97,0xd3d8dc8daab8da8d,0x909e973ba09f8de8,0xbbbab9b8b7b096bb,0x30cb93fbb9eb3dbc,0xa21269212e972c1c,0xd43219d4da209d4c,0x423c42e9734ea229,0x6926926c45c244c2,0x9d1718c7c3692692,0x17079d69d59d49d3,0xc20ac29c15170715,0x57dccc051515151b,0xc9db9da9d99d89d1,0x320d10d00dfcec73,0x575760d50d40d30d,0xd0a0d90d80d70d7,0xd9df97e0dd0dc0db,0x1adca0adf9de9d9a,0xd3714ada913ad2ad,0xfa9ad8ad7ad6ad5a,0x1da9f0df97badaad,0x51d41d31d21d11d0,0xda991d81d71d361d,0xdd1dc1d3b1da93a1,0xadcadaa6f97f1de1,0x10bdc91fadeaddad,0xf9730b62bd1bd367,0xd632d22d12dc902d,0x682d72d62d352d42,0xb2da2d6392dc93c9,0xbd5bd04bd3bd3c2d,0xf2de2dd2d03ec036,0x31eaba323d13d03d,0x53d43d033d0bfa30,0xa3d93d383d73d63d,0x147bd171c3d3b3d0,0x15133d4002d4f0d5,0xd3d4150abd9bd8bd,0xf3d0510424e3d242,0xdcbd15bbd139104d,0x1d5139896b0ebddb,0x4d5143d39012d390,0xd89044d34d8924d1,0xa474d64d01515154,0x9c3c7b439fbd4399,0x2d21d11d470d49fc,0x184d0a53dd2d32d2,0x12cd1cd49450cd49,0xd4cd0494d2a1a3cd,0xd49d3d406cd1b45c,0xa4c4db4da4d24d14,0x5df4de4dd4d2a1a0,0xd45d35d25d4915d0,0x1928b85d75d65d55,0x961931d280d800d2,0xde2d19da28cd7cd1,0x23a6c4db4da4d263,0x828a5d95d4a94d4a,0xcd821282acd9cd12,0xdb5d3a84d682825b,0xd2b20ccde5dd5dc5,0xd419419aa40ecddc,0xa610dd591f5d0afc,0xdd3b42dd1dd006d3,0x1d490d5910dac403,0x973df2d442d651d4,0x26d16d3a60a434d5,0x65966d56d46d436d,0x2a6d696d86d76d59,0x6d4a25dd4dd99ca,0xd02f5d2a1a122921,0xdd4b29dd8dd7dd6d,0x94c2ab9bcdd0bdda,0x61d2a0d299920d29,0xde3d283d03d52d99,0x6d26d16d4a2a1a44,0x229e6dd6dc6db6d3,0x7d07df6d29229229,0x57d3047d37d27d1,0xed0edfddeddddd05,0x77d67d0b6d95d091,0xd0330d235c2cbbb,0x23ed2ed62d371d2b,0xd46de4dd4d2023ea,0x1202026a5a67d3c6,0xd4ed97d87d021202,0xd5a7ed6ed4b2b25e,0x1408ed43ba46a57,0xd3bbedaed1b419ed,0x6cdba7d6a5adedce,0x72d81d4c0d040dbc,0xd454d0493d3413d0,0x6a5a0e6dd6da5df4,0xdf7de7dd7dc7db7d,0xfedeed0a7d318d08,0xebb7d056d8905d03,0x91d50fd179179279,0xd1fd1a3d79082d79,0x1c7d2066d215d52f,0x8d28d0151503fd15,0x156fd5fd4fd1d913,0x96a1d51d92fb07fd,0x2625d151b3dd90d,0xd8fd348d6051d7d2,0x76d235d0bfdafd9f,0x101ffdefddfdcfd0,0x103230c010101010,0x6d245d1092d3b1d0,0xd55d10e00e030108,0x1c68d58df6d96db5,0xc1d3d0d050dcc7c3,0x20e5b35b3a2d6d1d,0x5d64d0f3d30b630e,0xd77d317d07dc5d66,0xb650e40ef7de7d87,0xe06028d70e60e3b2,0xa8a7a68d01606180,0xea0e3fa90e8a58d7,0xf0ee0ed0e1bc0eb0,0x31e0121e11e01e4b,0xddc8c2c78d8a7a31,0xb2df1de1d3e0d060,0x74d004dc3d23dc2d,0xd27da6de5dd5d75d,0x7a48d38d08d97d37,0xe61e51e41e388d8a,0x85d0378d81e05071,0x88d18d047d6]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 27 = s24_d_7.length := by decide +kernel
def s24_P_8 : List (List Nat) := [[17,21,54,55,56,57,58,59,60,61,62,63,64,65,66,67],[68,69,70,71,72,73,74,75,76,77,78,79,80]]
def s24_d_8 : List (List Nat) := decS s24_W 1 [0x413205]
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 27) (nx := s24_x_7) (decH s24_P_8 31 [0x2919098716054312,0x9998979695949390,0xa1a0af9e9d9c9b9a,0x3a2]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def stop_T : Nat := 17653236207982878754
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,1,9),(4,6,22),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (2863311530,4,[1,3,4,2],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966855136706560,4,[2,1,4,0],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,1,4,3],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14699973487531969536,4,[2,5,4,0],false) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (2459565876494606882,4,[5,3,4,2],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,5,4,3],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (16711680,3,[2,0,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (15728880,3,[4,0,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],false) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (37529424241186,3,[5,3,2],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14355223815585792,3,[2,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925373025976320,4,[1,2,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13511005043687472,3,[4,0,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (22518341739479120,4,[1,4,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (42949672970,3,[1,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (687194767520,3,[1,5],true) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2814749767761920,3,[1,5],true) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (16557098929935,6,[5,1,0,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,6,[5,1,0,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71776119077928960,6,[2,5,1,0],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (67555025218437360,6,[4,5,1,0],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4294967295,6,[2,4,0,3,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,0,4,5,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,3,5,4,2],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (281470681808895,8,[5,2,0,3,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,5,1,0,3],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,5,0,3,1],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18374966859414961920,9,[2,5,4,1,0],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(2863311530,4,[1,3,4,2],true),(18374966855136706560,4,[2,1,4,0],false),(12297829379609722880,4,[2,1,4,3],false),(14699973487531969536,4,[2,5,4,0],false),(2459565876494606882,4,[5,3,4,2],true),(9838263505978427528,4,[2,5,4,3],false),(16711680,3,[2,0,1],false),(15728880,3,[4,0,1],false),(187647121162240,3,[2,1,3],false),(37529424241186,3,[5,3,2],true),(14355223815585792,3,[2,0,5],false),(23925373025976320,4,[1,2,5],false),(13511005043687472,3,[4,0,5],false),(22518341739479120,4,[1,4,5],false),(42949672970,3,[1,5],true),(687194767520,3,[1,5],true),(2814749767761920,3,[1,5],true),(16557098929935,6,[5,1,0,3],false),(1085086035472220160,6,[5,1,0,3],false),(71776119077928960,6,[2,5,1,0],false),(67555025218437360,6,[4,5,1,0],false),(4294967295,6,[2,4,0,3,1],false),(3689348814741910323,7,[2,0,4,5,3],false),(12297829382473034410,8,[1,3,5,4,2],true),(281470681808895,8,[5,2,0,3,1],false),(18446462603027742720,8,[2,5,1,0,3],false),(17361641481138401520,8,[4,5,0,3,1],false),(18374966859414961920,9,[2,5,4,1,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(13,[]),(8,[]),(7,[]),(6,[]),(14,[]),(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(10,[]),(22,[]),(21,[]),(15,[]),(22,[(0,1,4)]),(9,[]),(4,[]),(17,[]),(12,[]),(17,[(1,0,1)]),(22,[(2,0,2)]),(19,[(1,1,2)]),(19,[]),(20,[]),(23,[(1,0,2)]),(17,[(2,0,1)]),(22,[(2,1,3),(0,1,4)]),(23,[(3,0,2)]),(23,[(2,0,2)]),(22,[(0,0,2)]),(22,[(2,1,3)]),(17,[(3,0,2)]),(26,[(2,1,4)]),(23,[(3,1,2)]),(25,[(1,1,2)]),(22,[(0,0,1)]),(20,[(1,1,2)]),(23,[]),(24,[(1,0,4)]),(22,[(2,0,3)]),(17,[(0,2,3)]),(23,[(3,0,2),(3,3,4)]),(26,[(1,1,4)]),(21,[(2,2,4)]),(20,[(2,1,2)]),(25,[(2,1,2)]),(24,[(2,0,4)]),(23,[(0,3,4)]),(22,[(0,1,3)]),(18,[(1,0,1)]),(18,[]),(23,[(3,0,2),(0,3,4)]),(27,[(0,0,4)]),(23,[(0,0,2)]),(23,[(3,3,4)]),(22,[(0,0,3)]),(26,[(2,2,4),(1,1,4)]),(17,[(0,0,1)]),(27,[(0,1,4),(1,5,3)]),(23,[(1,0,2),(3,3,4)]),(27,[(1,3,4),(2,1,4)]),(27,[(3,1,3),(1,5,4)]),(24,[]),(23,[(3,0,4)]),(27,[(2,1,3)]),(26,[(3,1,4)]),(23,[(3,2,4)]),(17,[(3,1,2)]),(17,[(3,0,1)]),(27,[(0,0,4),(0,0,2)]),(27,[(1,1,4)]),(24,[(0,2,3),(2,0,4)]),(17,[(0,0,2)]),(27,[(3,1,4),(1,5,3)]),(23,[(2,0,2),(3,3,4)]),(26,[]),(25,[]),(25,[(0,2,3)]),(24,[(0,2,3)]),(24,[(3,0,2)]),(23,[(0,0,4)]),(27,[(0,1,3)]),(24,[(0,0,4)]),(27,[(1,1,3)]),(27,[(2,0,1)]),(17,[(0,1,2)]),(20,[(3,1,2)]),(24,[(0,2,3),(3,0,2)]),(27,[(1,1,3),(3,2,5)]),(22,[(3,2,3)]),(27,[(3,1,3),(3,5,4)]),(23,[(1,0,1),(2,0,2)]),(20,[(1,1,2),(3,0,4)]),(18,[(3,0,2)]),(24,[(2,2,4)]),(26,[(0,2,3)]),(24,[(0,0,2)]),(26,[(0,1,4)]),(24,[(3,0,4)]),(23,[(0,2,4)]),(24,[(2,2,4),(0,2,3)]),(25,[(0,1,2),(1,1,2)]),(23,[(0,0,2),(3,3,4)]),(26,[(1,1,4),(3,0,5)]),(27,[(3,1,3),(0,0,1)]),(27,[(0,0,1),(1,3,5)]),(27,[(3,3,4),(1,5,1),(0,0,6)]),(23,[(1,0,2),(3,1,5)]),(16,[]),(22,[(2,0,2),(3,5,3)]),(27,[(1,1,3),(0,2,5),(2,0,6)]),(27,[(3,3,4),(1,5,1),(2,1,4)]),(27,[(1,3,4),(2,1,4),(3,1,3)]),(27,[(0,3,4)]),(24,[(0,2,4)]),(26,[(2,2,4)]),(27,[(3,3,4)]),(25,[(0,1,2)]),(27,[(3,1,3)]),(25,[(3,1,2)]),(24,[(0,2,4),(3,5,0)]),(27,[(3,3,4),(3,5,1)]),(26,[(2,2,4),(2,1,4)]),(20,[(0,1,2)]),(27,[(1,3,4)]),(27,[(2,1,4)]),(24,[(3,0,2),(1,5,4)]),(27,[(0,0,3),(2,4,5)]),(22,[(3,0,3)]),(23,[(0,0,2),(0,3,4)]),(27,[(0,1,3),(2,0,1)]),(27,[(1,1,3),(0,0,2)]),(27,[(1,1,3),(2,0,2)]),(27,[(1,1,3),(0,0,1)]),(27,[(1,1,3),(0,0,5)]),(26,[(1,1,4),(0,0,5)]),(22,[(0,2,3)]),(23,[(1,0,2),(3,3,5)]),(24,[(3,0,4),(3,5,2)]),(23,[(2,0,2),(3,0,2)]),(27,[(2,1,3),(2,4,5)]),(24,[(2,0,4),(2,2,5)]),(27,[(2,1,3),(0,0,2)]),(27,[(3,3,4),(2,1,4)]),(18,[(3,1,2)]),(23,[(1,1,2),(0,0,2)]),(23,[(3,1,2),(1,0,5)]),(23,[(3,1,2),(2,0,2)]),(27,[(2,1,4),(3,1,3)]),(27,[(2,3,4)]),(24,[(0,2,3),(3,0,2),(1,6,4)]),(23,[(0,0,2),(1,1,5)]),(27,[(1,1,3),(3,4,5)]),(18,[(0,2,3),(1,0,1)]),(23,[(2,0,2),(1,5,1)]),(23,[(3,0,2),(1,5,1)]),(22,[(2,1,4)]),(27,[(0,1,3),(1,1,3),(3,5,6)]),(21,[(0,1,4)]),(22,[(0,0,2),(3,5,3)]),(27,[(1,1,3),(0,0,2),(3,6,5)]),(27,[(1,3,4),(2,1,4),(1,1,3)]),(23,[(1,0,1),(3,1,2),(2,0,2)]),(27,[]),(26,[(0,2,4)]),(27,[(0,1,4)]),(27,[(3,1,4)]),(27,[(0,0,3)]),(27,[(2,0,3)]),(27,[(0,0,2)]),(27,[(2,0,2)]),(27,[(0,0,1)]),(24,[(0,2,4),(1,5,0)]),(27,[(3,3,4),(1,5,1)]),(24,[(2,2,4),(1,5,0)]),(24,[(2,2,4),(3,5,0)]),(23,[(1,0,1)]),(23,[(2,0,1)]),(23,[(1,1,2)]),(24,[(0,2,3),(0,0,4)]),(24,[(0,2,3),(1,0,4)]),(24,[(0,2,3),(3,0,4)]),(24,[(0,0,2),(1,5,4)]),(24,[(3,0,2),(0,0,4)]),(27,[(0,0,3),(1,5,1)]),(27,[(0,0,3),(3,5,1)]),(22,[(3,0,1)]),(22,[(1,0,3)]),(27,[(2,0,3),(1,5,1)]),(27,[(2,0,3),(3,5,1)]),(27,[(0,1,3),(1,1,3)]),(27,[(0,1,3),(0,0,2)]),(27,[(0,1,3),(2,0,2)]),(27,[(1,1,3),(0,4,5)]),(27,[(1,1,3),(2,1,3)]),(27,[(1,1,3),(0,2,5)]),(23,[(1,0,2),(0,3,5)]),(27,[(3,1,3),(2,1,3)]),(27,[(3,1,3),(0,0,2)]),(27,[(3,1,3),(2,0,2)]),(27,[(2,1,3),(2,0,5)]),(27,[(2,1,3),(2,0,2)]),(27,[(2,1,3),(2,0,1)]),(27,[(2,0,1),(1,5,3)]),(27,[(3,3,4),(1,5,1),(2,0,2)]),(24,[(2,2,4),(0,0,2)]),(23,[(1,0,1),(3,1,2)]),(23,[(2,0,1),(1,0,2)]),(27,[(2,1,4),(1,3,5)]),(23,[(3,1,2),(2,0,5)]),(27,[(2,1,4),(2,3,5)]),(27,[(0,1,4),(3,1,3),(2,0,2)]),(27,[(3,1,4),(3,1,3),(2,0,2)]),(27,[(0,1,3),(1,1,3),(2,0,2)]),(26,[(0,1,4),(1,5,0)]),(27,[(0,1,3),(0,0,2),(1,5,6)]),(27,[(1,1,3),(2,1,3),(2,0,2)]),(27,[(1,1,3),(2,0,2),(3,6,5)]),(22,[(0,2,3),(2,0,5)]),(22,[(3,2,3),(3,5,0)]),(27,[(1,1,3),(3,2,5),(3,6,0)]),(27,[(3,1,3),(2,1,3),(2,0,2)]),(23,[(2,0,2),(3,0,2),(3,3,4)]),(27,[(3,1,3),(0,0,1),(2,4,6)]),(27,[(3,3,4),(2,1,3),(1,6,4)]),(26,[(2,2,4),(1,1,4),(3,0,6)]),(27,[(1,3,4),(2,1,4),(1,3,6)]),(27,[(1,3,4),(2,1,4),(2,3,6)]),(27,[(1,1,3),(2,3,4)]),(27,[(3,1,3),(2,3,4)]),(23,[(2,0,2),(1,5,1),(3,3,4)]),(27,[(0,1,3),(1,1,3),(3,5,6),(3,2,7)]),(27,[(0,1,3),(1,1,3),(3,5,6),(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,13,17,21,22,23,29,30,31,34,35,38,39,42,45,46,47,50,51,52,53,54,55,58,60,61,62,63],[0,2,3,4,6,7,8,9,10,11,12,14,15,16,18,19,20,24,25,26,27,28,32,33,36,37,40,41,43,44,48,49,56,57,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,8192,131072,2097152,4194304,8388608,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,549755813888,4398046511104,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,4,8,16,64,128,256,512,1024,2048,4096,16384,32768,65536,262144,524288,1048576,16777216,33554432,67108864,134217728,268435456,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,8796093022208,17592186044416,281474976710656,562949953421312,72057594037927936,144115188075855872,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 234 234 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaa00aa00aa00aa00,0xffffffffcccccccc,0xaaaaaaaa,0x3333333300000000,0xf0f00000f0f0,0x2222222222222222,0xf0f00000f0f00000,0xffffffff22222222,0xcccccccc,0x55ff55ff00000000],[0xcccccccc00000000,0xcccccccceeeeeeee,0xeecceecceecceecc,0x33333333cccccccc,0xf0f0f0f000000000,0xa0a0a0a0a0a0a0a0,0x22222222,0xf0f0f0f0,0xaaaaaaaa00000000,0x3030303030303030,0xaa00aa00eecceecc,0xffff0000cccc0000,0xffffffffaa00aa00,0xffff0f0fcccc0c0c,0x44cc44cc44cc44cc,0x88888888aaaaaaaa],[0xaaaaaaaa22222222,0xf0f03030f0f0,0xf0fffff0c0ccccc,0xdddddddd00000000,0xf0f0f0f0c0c0c0c0,0xa0a0a0aaaaaaaaa,0x55ff55ff44cc44cc,0xaaaaaaaa88888888,0xddffddffcccccccc,0xff00ff000f000f00,0xffffffff30303030,0xffff0000cccc,0x55ff55ff00220022,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xccccccccfcfcfcfc],[0xeeeeeeeecccccccc,0xfcfcccccf0f00000,0xffffffff88888888,0x2a2a2a2a2a2a2a2a,0xaa00aa00faf0faf0,0xcfcfcfcf00000000,0xfcfcfcfccccccccc,0xaa00aaa0aaa0aa,0x7777777700000000,0x77ff77ff22222222,0x88008800cccccccc,0xbb33bb33aa00aa00,0xf0f0f0f020202020,0xffffffffa0a0a0a0,0x33330000cccc,0xa0a0a0a2a2a2a2a],[0x22222222aaaaaaaa,0x3f3f3f3f00000000,0x8888888822222222,0xaa00aa0022002200,0xc0c0c0c0e0e0e0e0,0xc0c0c0c0eaeaeaea,0xc0c0c0c0f0f0f0f0,0xcccccccc44444444,0xeac0eac0eac0eac0,0xeecceecc00000000,0xf2f2f2f222222222,0xffffffffc0c0c0c0,0x30303030,0xecececec,0xeecceecc,0xf0f02222f2f2],[0xaa00aa88aa88aa,0x303333300000000,0x30333330c0ccccc,0xf0f0f0fcccccccc,0x1133113300000000,0x2222222200000000,0x2222222288888888,0x22222222f2f2f2f2,0x2a002a002a002a00,0x30303030babababa,0x30303030c0c0c0c0,0x33330000cccc0000,0x33330303cccc0c0c,0x3333333320202020,0x3333333322002200,0x3f003f000f000f00],[0x3f003f003f003f00,0x44444444cccccccc,0x44cc44cc44ee44ee,0x44cc44cc66ee66ee,0x44cc44cceeeeeeee,0x5f5f5f5f00000000,0x5f5f5f5f4c4c4c4c,0x80aa80aa80aa80aa,0x80aa80aaa0aaa0aa,0x88888888f8f8f8f8,0x8a8a8a8a8a8a8a8a,0xaaaaaaaa0a0a0a0a,0xb3b3b3b3a0a0a0a0,0xbabababa30303030,0xbb33bb3300000000,0xc0c0c0c030303030],[0xc0c0f0f03030f0f0,0xccccfcfc0000f0f0,0xdfdfdfdfcccccccc,0xe0e0e0e0c0c0c0c0,0xeac0eac0eae0eae0,0xeaeaeaeac0c0c0c0,0xecececececececec,0xeecceeccaa00aa00,0xf0f00000f0f03030,0xf0f0c0c0f0f03030,0xf0f0f0f080808080,0xf8f8f8f888888888,0xff00ff0022002200,0xff00ff0033003300,0xff00ff00cf00cf00,0xff00ff00cfcccfcc],[0xffffffff44cc44cc,0xffffffffeecceecc]]
def stop_P_5 : List (List Nat) := [[0,2,1,5,8,9,109]]
def stop_d_5 : List (List Nat) := decS stop_W 31 [0x996964940992696,0x3b64940996954914,0x91023b1964914099,0x26da61403c23b64,0x2c66749026196494,0x6490260919649402,0x26299a6140990c69,0xa1d6409969598610,0x612a065ad9671406,0x8961959671089619,0x2bb6140b2d892610,0x861021a198614089,0x14069ca9640b921a,0x268ad9614a026d96,0x3a9614021aca610,0xa961503a98a614a5,0x5003d3a9615072d3,0x931d61503a990d61,0x1503a]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_5 9 [0x346105120]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 31 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[2,0,4,1,3,11,16,5,6,7,9,10,14,17,8,19],[241,249,27,243,246,250,62,93,112,113,151,163,234,235,236,240],[245,248,253,254,256,257,20,22,42,111,162,231,237,238,239,242],[244,252,255,258,259,260,32,61,109,110,158,159,225,226,227,228],[229,230,232,233,247,251,261,262,263,264]]
def stop_d_6_0 : List (List Nat) := decS stop_W 40 [0x4099664914099267,0x2664914065a6491,0x649140266973a494,0x91402ac649402669,0x23b649140263b74,0x6649140260a74914,0x4914026097749402,0x1039266494026096,0xb926749102619649,0x7491403c26749140,0x2309197749502319,0x97750aa231974950,0x9969296140992692,0x973a140269297140,0x140260c6140260c6,0x92629714026da297,0x9771026291977103,0x9260929714022c62,0x6610260929197103,0x1402bb2961410d02,0x3c9a9715023299a7,0x9a6158b23c961450,0x392c96a0971523c9,0x69714099fa369715,0x1409931c]
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 31) (nx := stop_x_5) (decH stop_P_6 156 [0x5a4a349319eb3a49,0x190101616163193b,0xf935a3a119094a10,0x9091f9093b104903,0xa049195b4b04901f,0x96196b0999790196,0xb10360303a961961,0xa917905b317a9794,0x35355a4a7b153a49,0x1971616167b15591,0x793957a60651956a,0x91fa6065196b3c51,0x6407a4c63593493a,0x6c515c0e9da0da60,0x51]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 40 [0x926987140231a697,0x9771409936971409,0x9369596140993695,0x5987714099687409,0x674000d366140996,0x14065a8714026b1d,0x365a7714065ad977,0x673a4026986712a0,0xfa2669873a140892,0x79366140fa268740,0x8740261c698740fa,0x266959877402669,0x8966140892691d74,0xc671408965967140,0x103989266140892b,0x8926e97108926196,0xfc2861402cc66140,0x6da8774079686140,0x6877102619871402,0x8714021a8614021a,0xb926598710261959,0x2bb8614db0268740,0x236614036a96140,0x18b]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 31) (nx := stop_x_5) (decH stop_P_6 162 [0xa5151bb90917d909,0x512a5ea5b92a0a1e,0x292291b690a2a569,0x29429429429b920a,0xa49bc18183819981,0x9202292720948a18,0x9282742942942942,0x8c80889087c818b,0xa01a31a3cc08c908,0x830938b7c9893131,0x7097094092097993,0x9209d92391398909,0x89ac91faaa9a099d,0x29b04098b27229aa,0x464646420]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 40 [0x236da714026dad97,0x977102619d9712a0,0x2a026d96140ba26d,0x4a02367102369a61,0x266c7714026ca771,0x1a67102368a77140,0x710231a196103923,0x26ca597140b9231a,0x5977150893197140,0x793198715089319,0xa95c7158b0238775,0x771503a919771503,0xa503a961450ba3a9,0x9d0d71503a92b612,0x145039ca9714503a,0xd3a9714503a911d7,0x1503a921d6145062,0x393a961503a95c6,0x8b0361503a919615,0x936714a507937715,0x71507938a7740b07,0x23ea71402793eb7,0xd715023ea8a714a5,0xa5023d9771502360,0x14]
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 31) (nx := stop_x_5) (decH stop_P_6 123 [0xba1779890b1916a7,0xa190fb01900b1039,0xba397a0e90e9ca08,0x97ca391759272592,0x52b5056906906903,0xc989ab18aaab9a2b,0x2cb02020bb22c042,0x20241c209b202020,0xd202fc09cec2dc0,0x592bb0404040ac40,0xba739101cb592594]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 9 [0x3099a7150238ad97,0x9714a50230971502,0x503098a7714a5030,0x236150239a80d771,0x4023f1d0971463d0,0x1402309eb71]
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 31) (nx := stop_x_5) (decH stop_P_6 10 [0x506db0cca739739]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 129 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[2,0,4,1,3,5,11,9,6,10,8,19,16,15,7,14],[22,27,20,17,37,21,52,42,26,60,30,75,161,61,71,72],[28,34,88,92,104,155,158,13,45,50,101,108,256,274,286,24],[32,44,62,70,94,110,127,146,148,156,160,240,244,251,260,261],[263,264,295,303,305,308,309,328,330,29,89,90,103,107,121,139],[151,152,159,207,208,215,216,243,245,246,247,248,249,252,253,254],[255,268,271,275,276,277,278,279,280,283,292,293,296,298,299,300],[310,312,316,317,318,321,327,329,343,344,347,355,356,357,358,25],[58,91,93,111,136,144,145,147,149,150,153,154,157,210,217,218],[219,221,234,235,236,237,238,239,250,259,262,265,266,267,269,270],[272,273,281,284,285,287,288,289,290,291,297,301,302,304,306,307],[311,313,314,315,319,320,322,323,324,325,326,331,333,334,335,336],[345,346,348,349,350,351,353,354,362,31,35,40,54,56,57,74],[83,87,102,105,106,109,123,137,138,140,141,142,143,205,206,209],[211,212,213,214,220,222,223,224,241,242,257,258,282,294,332,337],[338,339,340,341,342,352,359,360,361]]
def stop_d_7_0 : List (List Nat) := decS stop_W 40 [0x231979b15039237,0x89b1450b92389b15,0x23fb79b145013d23,0x715023fb19715039,0x2302d714523d023,0x2664914026297145,0x74914502f9749140,0x50230a849145027a,0x987494502374914,0x4502309749145023,0x3197491503923749,0x91450b9238491502,0x2374914503c2384,0x714026d96491433d,0xaa230a8140aa2629,0x2377450aa2371450,0x50aa2319715039aa,0x9629614099262971,0x29714065a2961409,0x4026692973a14026,0x26297140260a2971,0x9614026092977140,0x1026291961039262,0x629e97140b926297,0x714502f92981402]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 473 [0x4593c913130301a0,0xd1a431a450d41a43,0x942c92142450d450,0x4040935095c9212c,0x91a91a91a9140941,0x4d94d13a9c3da91a,0xdd4dc4d013b4da9a,0xdc3df9d05a02c3e4,0x3c0a9010e0d3a90a,0x8aa908aa901df0d,0xf4d331d021d1311d,0x108b08b063d03030,0x97083d030a902c30,0x703c707373e0d4a,0xf0d08d020d074c07,0x901d73973972598b,0x3903011d341d3973,0x21d1039d03050303,0xd32ac941d4c2a12a,0x303f4db8d331d149,0xd030a90302c3040d,0x98913100d17a1040,0xa91a9100da913175,0x397397a9788d7313,0x424394394394751d,0x36493451d2c9e921,0x61d349694d349636,0x49a4d37676367676,0x1491317676171d31,0x1191314913149b4d,0x63b3b15a191c4d19,0xd4d182ad1ad13767,0x71d61d136763be4d,0x9e0d7297291363b3,0x2972972972972972,0x7649717573c19749,0x7529756c5c74905d,0x497178a74917671b,0x15297115d01df0d7,0xc7c4974974974975,0xc3931b31b11d3538,0xd1513131b31b37c5,0x325d53538c6c6321,0x335d53535297531d,0xba91935195352975,0x159d8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 40 [0x232981b145023298,0x15039232981450cb,0x9298715023291987,0x3092919815039230,0xd714510d02371502,0x502340d7145023e0,0x984c14502793814,0x502341d74c145023,0x3c98145092d23714,0x392793c977145079,0x987145023d1d815,0x53923c97714503c9,0x9714503c90959871,0x32d3098153923c95,0x4502c96a09814502,0x3697153923c90971,0x7140992687140992,0x993659771409936,0x236714000d236714,0x14023650d783d140,0x402367140236b0d7,0x87140252d36773d1,0x7140365a7140265a,0x4026873a14023697,0x793673a4026863a1,0x3a402365973a402]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 501 [0xd297190932982909,0x5c58d390393395d3,0x9151d4c69145d393,0x93393c96916c6916,0x241de91e97cd8d33,0x3933925d3398c1e9,0x6959694394394393,0x596940d596989759,0x695973df90d3d697,0x69ea691976989197,0xf96939481d0869ea,0x3969ab6955d39439,0x9900b690b39039f9,0x990f9039099b9990,0x90881d0ab0b965d0,0x690ab39010690106,0x91d8510390290290,0x91ab1f90191dd9f9,0x9039d9f94f9d9f93,0x85d75d64aa0df903,0xd61da0d6b4964b19,0x1d616ba1da0d4a71,0xb1961966bd1dc1db,0x914a0910914a166,0x13f1de1d1a1d3891,0xdb90979097932592,0x995d2091e1d09b1,0xaa67967909b90979,0xc1d296aa67962961,0x84282926f1daad1d,0x2495d2616218aa86,0x500907907942521,0xa0fa05057900904a,0x649196496079050f,0x6196196196296119,0x24a092aa09229619,0x7942092094092409,0x7904901050490790,0x218aa82492820405,0xd891449242492498,0x91389189a918913a,0x8902d13891894598,0xb0d79249b0d79493,0x5db91a5d02db0d79,0xb195a25a1924979b,0xd25a2592421925b3,0x95b2125a595a59c5,0x2592135b12425925,0x626eb12eb2eb2131,0x2912911929462124,0x9192919291929119,0x29192]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 40 [0x23669814023651d7,0x98140fa2367140fa,0x2669871402361c6,0x9366974026698614,0x9871402366984027,0x3669597140236695,0x9266140892687402,0x6871402ec6871408,0x7140260a8714025b,0x7140268714027968,0x260987140265987,0x2619861039268614,0x6e987140b9268710,0x6ab6140fc2361402,0xc720d14023671402,0x1b14023671402368,0xe2d2367140cb2367,0x79367140267c6140,0x9710392793677140,0x40236da810279361,0x26d97140236da771,0x3677140360977140,0x710236197710392]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 622 [0x21240921092eb092,0x69de3d4209209209,0x252d5d1821975d62,0x9e3d09b97909796,0x9b909f5d8e5d091,0xd44db96097909579,0x6d85d6144d4b279,0x24289e5d21812521,0x151222d12d5b4a1d,0x123131306dd5d85b,0x21246184628f5d62,0x12d19b1d6810d194,0xa8d19184b7961518,0x6796822dfb19c1d8,0x3dfb1962961fb679,0x818129d1d6fb686f,0xa718973813818181,0x18c5d13104d4ad14,0x899c787189789789,0xa87170d7316d732d,0x352d142d70d78a88,0x817a8170d1862d38,0x589326d538138181,0x535093534595336d,0x89288987a8235459,0xd24ac28929a2124,0x2de1d63d09c0901,0x4ac08946d0412d0,0x108a0109a0405bc,0x66d56d032d890f3d,0x2d089f1d05489014,0x98238d8dccc0892,0x3542d34289242592,0x39a39a340439a39a,0x383ccbc23131552d,0x2323dc28972d2692,0x459376d45962d459,0x5495459459459459,0x495495154954936d,0x2511954951195195,0x295492549549215,0x5152925125295029,0x204d280d646280d2,0x149180d149142426,0x82d192ac19219213,0x9d93943943941924,0x3946a86d39439433,0xd230d42126924394,0x10d0926462621230,0xa6d96d2b09790979,0xb909b914d2b09679,0x19b9092bb96b9565,0x7014db9646d05d2b,0x96d01a5d72b3c09c,0x1b2d03a2d92d0707,0x90b9194192491920,0x9039030d95c0b90b,0x790b9b6d06a0b90d,0xc6c0a790a7969c6d,0x9569526260a192db,0x66]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 40 [0xba23687140b92368,0x2b7712a023677140,0x6140231a67710236,0x714027a66140231a,0x9236597140360959,0x5981023619597103,0x4022c367140b9236,0x266a6140266a0971,0x1971039236097140,0x714026ca61023609,0x14023bb614db0236,0x892f971406b2367,0x714507ba2d238145,0x7b23197150397b23,0xd371450c2d237150,0x5023f91981450242,0x3715023f91959871,0x4508935977145089,0x92371450892bc381,0x1508923197150398,0x2cc3714508923e98,0x8714502301d71450,0x392793887450793,0x9881502793198815,0x4502793e]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 437 [0xd6d02529238c2d19,0x95924d504790a2d5,0x2d05009a6d05b5d0,0x906905e6d009009b,0x90790796a07907,0xd024d09009010f8d,0x4b1962969bca6093,0x621962969bca6ca6,0x9499bca492956dca,0xd04966dca494b062,0x102917d007d629f6,0xd21913149100d149,0x4209d1921921982,0x29029030503f6d29,0x9029029029052903,0x2a62a67907d62902,0xc2a62a6067965461,0xcd2d19b93817d46c,0x29b20c2420920c2d,0x9426242609215d0c,0x14209209240920c0,0x7a8909891317a17a,0x946a043d94d94131,0xa46a43947cd946ad,0xe9427921e92e9426,0x2dc2d8515152628c,0x95872d51095095d,0x476d35d529098515,0x3818145454095419,0x1303030303019319,0x53195350ac90a323,0xa212a69229029029,0xd0809c590189d10,0x8032d590801ec02,0xd9383716d3808e2d,0x9393db0db3d942d3,0xc1e952d313db3dbd,0x8d48593e9c93e2de,0xa9826d5855962d36,0x5908080805295818,0x9e9027d4d9fc08ac,0x4fc216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 40 [0x1959887150231988,0x450b923598815023,0x9198815039230988,0x145db02388150230,0xabf0d614506b2388,0x23714023e1d61402,0xb14502309871b450,0xcb2371b450230971,0xa96714503a977450,0x7715039793714503,0x793e97715079319,0x3771450ba7938745,0x507932b7712a5079,0x82d236158b023671,0x198140b027937150,0xba23ea8715023ea,0xd9812a5023ea7145,0xba23d9871502319,0x9812a5023d97145,0x230919871503923,0x1977150393097715,0x450ba30987150309,0x92b7712a50309771,0x67150239a7715030,0x714a50237150239a]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 357 [0x1fc51bc69515c9ec,0x99d1e9c9e2de91e9,0x838230d439dc8cc1,0x9598bb5872d5383,0x34d5495154955948,0x73d07b0290290131,0x929092972972959,0x7d0ea0ea5ad00929,0x7d57d059447d0ea3,0xda9ad48ad7ad6ad6,0xdda0da40bad2aad0,0x2d0da082dda04081,0x77d040da4003d24f,0xd87d2420404f2d04,0x4196403d37dfc2a9,0x2047d1941941913d,0xd090d97d57d090d0,0x1a020267d0202090,0x9486dd0d3955dc0d,0xdd0dc0d77d1a27d3,0x269c969478dd0dc0,0x627b21246a7d2119,0x303010ab7d1413d2,0x9059050690509010,0xec98dcadc7d00900,0x690a92dd7d10a4c,0xd075697010a2d5bb,0x439e7d070b2d70c8,0xc933d23923d29d0,0x54d43d2040401a04,0x8d707207bc9254d2,0x99020d020253d0e,0x3d0993a23d01c099,0x3abadad01c03a09,0xb6d3a65dba45d01c,0xa3a23d03a1c3aba0,0x7d69b7d64dc6d3ab,0x43d33d43d87dcbd,0xcb9964d69996999]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 26 [0x45023ca814a50236,0xb377145023a0d871,0x87140b0237714506,0x53d023771450236c,0xd2377150238a7714,0x614027aac67150f2,0x5027a1961503927a,0x7ae971450b927a71,0x971402370d614502,0x919597150393095,0x7145023ca5981503,0xb02359714506b359,0x9814502dc36a8140,0xa0919815039236a0,0x402361d097150236,0x23eb6140b0230971,0x140]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 129) (nx := stop_x_6) (decH stop_P_7 239 [0x816933dcb18dcb69,0x82999291581c2d81,0x61947b1941940b99,0x590fa0990fa13d0,0x1d6d50100b0bb099,0x70fa099070700b5,0x3de6db3d990bb099,0x3d97d74de7d5c7da,0x4da3db3d9953df95,0x99ba0990f90b9d07,0x491084dba099084d,0xa360d313149132c1,0xc93131360d360d31,0x8d03030103048d31,0xd130303083d30302,0x404040f2d4013134,0xd9dc9d42c903d2c9,0x459d2d1e9d181819,0x6546106506459459,0x19d4843606065ead,0xd24992152591d403,0x7d242192119426fa,0x5f7d59a7d515426f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 226 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[0,1,2,13,9,3,10,20,7,5,6,8,18,15,12,23],[26,24,4,25,28,41,21,30,36,31,69,17,68,32,29,33],[58,14,43,56,40,49,86,37,73,22,34,39,45,48,51,87],[47,55,64,67,35,50,59,46,54,66,74,11,44,57,81,124],[127,175,183,60,79,80,99,100,104,105,132,133,136,143,199,200],[53,72,75,83,85,91,95,97,98,101,106,122,128,135,173,174],[176,178,181,192,202,290,351,424,425,426,427,42,88,89,130,134],[193,195,196,204,255,309,52,70,82,102,103,115,118,120,123,126],[129,131,139,141,177,179,182,184,188,189,190,191,198,247,266,267],[268,269,270,271,272,273,276,277,278,279,287,288,291,292,293,296],[302,304,327,328,329,330,331,332,333,334,335,336,345,346,347,352],[353,354,361,362,363,364,368,369,374,380,381,382,390,391,392,393],[394,395,396,397,398,403,409,410,411,428,429,430,437,449,450,65],[90,121,125,137,138,142,180,185,186,187,194,197,201,203,234,235],[236,238,239,242,243,244,245,246,248,249,250,251,252,256,257,258],[259,260,261,262,263,264,265,274,275,283,284,295,297,298,299,300],[307,308,310,311,312,313,318,319,320,321,322,323,324,325,326,338],[339,340,341,342,344,350,355,356,357,360,366,367,370,371,373,376],[377,383,385,386,387,399,400,404,405,406,408,412,413,414,417,418],[419,420,421,422,423,435,438,444,445,446,447,451,452,453,454,455],[456,458,71,84,114,116,117,119,140,237,240,241,253,254,280,281],[282,285,286,289,294,301,303,305,306,314,315,316,317,337,343,348],[349,358,359,365,372,375,378,379,384,388,389,401,402,407,415,416],[431,432,433,434,436,439,440,441,442,443,448,457,459]]
def stop_d_8_0 : List (List Nat) := decS stop_W 40 [0x5023fb79b1450237,0xb19715039234b714,0x450b9234b8150234,0xc0d71450234be981,0x9145023298145023,0x23d974914502374,0x371450aa23298145,0x7140262961450aa2,0x230a29814502f929,0x9871450232981450,0x3923297145023092,0x2981502329197150,0x2329e981450b923,0x2371450d2d237145,0x145023c1d74c1450,0x23c9814502793c98,0x145023c959871450,0x23c96145023c9098,0x5a71409923671539,0x73a1402367140236,0x7140268614023669,0x402360a714025b36,0x4023671402793671,0x3609714023659771,0x1402]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 226) (nx := stop_x_7) (decH stop_P_8 1192 [0x9d059d51d08059a9,0x183900e1879d51d6,0xd808b0d808081398,0x51d80851d0851db0,0xb0d339313593b930,0x9b959b9388d30303,0x3199d089d88d105,0xe989d59d123de913,0x9010123d123d1e91,0xa10d90d999d69d1d,0x79d1da1da110edaa,0xa1da1daaada1aa13,0xd1dabada1da20e1d,0xa1381da1ba1da1bf,0x30103010a91da1b,0xa032a02a02a02a01,0xa12a5a2a02aa9d02,0xd5ab9d61d5a0dfd2,0xde9d12a5a59d9dc9,0xf9d44d82a8c02a61,0xad8c61d5a592a0ad,0xa30e183ad8c2ad01,0x940e61d1da2a12ad,0xa02a8c08c08c61d6,0xa039069010b908c2,0x40aa90a01a9b2d05,0x2a02a02a05a2a010,0x2a4ad02a5a2a02a0,0xd5ad12a30a3fb101,0xa316ad371d071d21,0xd21d371d30321d3d,0x21d371d8ad07ad71,0xd010ab0b0d0b0d03,0xad9ad4adb2db9da9,0x9dadcad010bad49a,0x4d4901d001d54d14,0xd194d084d01d74d6,0x59001d001db4da4,0x3c01ab10cac9d0ab,0x19b3a10103ccac4d,0x9d13a13a16a1413a,0xd3a13a19b13a5ade,0x13a9b54d141fadea,0x47bb474c4a941459,0x94a94046ad3444d8,0x4a9c4d64d4a94ca,0x43ae4dd4d4594a94,0x4590404d0d43a44c,0x7953d4b94b9404b9,0x433c0adf9d479eb4,0x3a043a53d40b94b9,0xc74d4b953db94594,0x105df4d594594593,0x14b7ad1ad1d0d14b,0xde91d0d4b84d1cfd,0x101d0d1d0d1f4dd4,0x4d08b8ad2ad108b0,0xec1005de4dd918b9,0x3ad13a13a150e3a1,0xca43aeca4d1ec13c,0xa13a60e13a13a13a,0x21d13aca43a1ab13,0x1ab13813a1ab13a1,0x98a398a13a1abb4d,0xbd70e8a38a4f94f,0x8a080e8af98a1bd8,0xb7a8a38a38af990e,0xf2d7af97a8af97af,0xb7afbf93c0bd7a6c,0x6c70df97a8a7af9f,0xdf979f97a07af97a,0x47f947a9725d7a15,0x98aa0e78a47387ea,0x1d79c1d15df9a97a,0xdea70dea9a35d7c,0xf91af98a1af9cb77,0x70df91af905af95a,0x1a5a1a7f91a06bf9,0xa1a5a381a6b81af9,0xb0e7955d1a45df95,0xd02bdb9798a7948a,0xf9793b70d3b797c1,0x793b479f9479b979,0xc1df9b979b93c1bd,0x2d394b3965d7945d,0x5de2d394b394b39e,0x9e2d3965d55d35d2,0xd3bd89694969b3d6,0xbdb3d98daad9adb3,0xd2c5bd62c6989694,0x75d6c0e2c698966b,0x969896985d6d0e2c,0x98d81d4981d49694,0xf0ee0e4969894969,0x81d4969496981d69,0x97bd81d6989bad49,0x6989698bd4969894,0xadc3dc2dc2d69c3d,0x989c3d9fdabd9bdc,0x94999cbd29bbd996,0x9896901e994975d2,0x11e499963d1bc2d6,0x9894931e85d9921e,0xd1bc2d893bd691b6,0xbd996989ebddbdda,0x6989692cd1cd0cdf,0xd4cd3cd063d063d0,0x7bd4bd01b015cdb2,0x5debddbdabd9bd01,0xdb5d32d032da5d19,0x106d0f5de5dd5dc5,0x89032d032d26d16d,0xcc98941ec989c95c,0x995d5cc9496cdc95,0x9c9898cd7cdc989c,0xdc989c99bc989c94,0x54d9b899b89acd9c,0x9649649c989c9a5d,0x9496c51e49f2dfbc,0x9fb49fbdbbd996c9,0x9496c49b5dfbbcd4,0xb949bcd8d496949c,0x56d9946dd8d36d49,0xbafda99956c996c,0x90bea0b8bd495bd6,0xe61e0b75d60b0cd2,0xb2dccdc5d64da971,0x36d4960b496ea649,0xb66d91dd1db9d1d6,0xdcdea2986dea76d0,0xd0b91deac96ea6c9,0xd60bbcecd91d0b91,0x1e81e4969fcd0b91,0xdd5a495a49696b9,0x3d496949c9496b49,0xb6bd49efd5aa949d,0x492cd1cdcbd292c6,0xa6dd3d96d49d5d5a,0x6b29c6d6bb6d2c6b,0xa1e993b992c29d3d,0x1d62dd1ddb93b85d,0xd99c953bc999a9d,0x9980d990b990b998,0x3b994969968db949,0xd63b49e5d74db999,0x9d1d6499980d9980,0xbe6d99d6d80d96d4,0x9953b993]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 40 [0x1023619610392366,0x236e97140b92367,0x23f9814502f98714,0x814507b23714507b,0xb3f98145023f981d,0x45023f90a8145025,0xf95987145023f981,0x1503923f97145023,0x3f9e9815023f9197,0x7145089238814502,0x502ec38814508923,0xa88145025b38814,0x1450279388145023,0x235988714502388,0x3871450230988145,0x8150231987150392,0x23e9881450b9238,0x2ab6145023ab7145,0x2371402371d61450,0x1450238c720d1450,0x45023714502312d7,0x30a81450cb2371b1,0x45023090a8714502,0x5079371450237c71,0x714]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 226) (nx := stop_x_7) (decH stop_P_8 1007 [0xd84d4b89bc894b89,0xda6d66d46d89bcf5,0x69896989bc89bcd6,0x6d8906d94d8b698b,0xec89ece6db6d76d5,0xdc916dec3ddc9a4d,0xc9c6d86d99c9494d,0xdc9abc9b1e89c989,0x4dab89ab89c9495d,0xc989c95295c926db,0x99011b01bf6d01b0,0x90290f9290109929,0x12902901b2902902,0xdb6ca6ca06a91290,0x1e36caa93ca6069c,0xc6069cdbc9616c9c,0xd06dd9cdba9caa99,0x9c09cdb329139c7d,0x291290a9290a9290,0x290290290290db0,0xa1d1efa129029029,0x5c1ca15c1fa1ca1f,0x1fa1529fa1db1fa1,0x61529fa1fa1fae1e,0x21fa19b19b1fa1f9,0xd25a232323232323,0xfa07d23232025ac4,0x92a9202e0d2db252,0x2052db2fa5ca202a,0x2ca2ca23232323ca,0x1e0d1e96dd12317d,0xd15251e0d14b14b,0x10d97dd0101e0d1e,0x17d07d99108b08b,0x2915db5295298a51,0x5295295295295295,0x100af6d05295129,0xb90a0180b93cd0b9,0xa06f6db94cd1cb91,0xd60a6067c1c60a60,0x16faf1eb98dd0a27,0xb90a7c6067c1cfa6,0x1197cadd09dd7c1c,0xb91907c07c1cbdd,0x95cd019019019019,0xa102e4a119011901,0x5c95d15c14a10a14,0x14a11984a11c14a1,0x14a1f9614a112e4a,0xba5d11984a14a19b,0x95197a0ab91914a9,0x9919e3d19f2d1951,0x8194a10a19b5d519,0x90a19cce3d190190,0xe3d67d57d47d37d1,0x8274c2590a227d62,0xaa9212c5d8a920a2,0x2124a77d21937d20,0xa2121b20a202cc28,0xb2821a0c28dd0a20,0x1821c824a10a2121,0x997d87d20a2d5d82,0x1979196190a19fb1,0x919791968d195195,0x1918194a1198199,0x7d190a19e5d5194a,0x4b1cc1e99dd1b7da,0xa7d247d1cc4bf5d1,0xb10d9add01cc1cc1,0x77d57d18b06d0108,0x1918a19119b7d87d,0x190acdd1916d1191,0xb4a11918a019197d,0x4a16a1babdd14a11,0xaddd4a11b1814a1,0x67d826d14a11c14a,0x31d09690900914a1,0xcd09009009009009,0x9590900900931d6,0x903922e31d3959,0x31d39593931d3909,0x90090395932e6939,0xe8d3959396959390,0x90290929029397cd,0x5b39e8d395939092,0x39f8d33959303093,0x9393398cdf8d3959,0x9009009009393395,0x9609d609d0900900,0xcd04d39ead29f3d0,0x9290290929029399,0xc7d29f3d3904d390,0x4d390cf3dfddedd,0x303093fad0973d39,0x3d36a35bacd14d5b,0x35b0ed35b14d5b37,0x747643395b35b14d,0x746a4740ed34c7d8,0x4746a474594766a4,0x6a47946a4794595b,0x435fddedd7947964,0x645947947946a796,0x1b0105907959479,0x1059013bcd105903,0x3236d24d25215d30,0xd224d1ed42e3237d,0x2edf7d32e7d03dd7,0xed3ed2303d324d52,0x73d34]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 35 [0x7931971503927937,0x814502793e981502,0x5023ea77145023ea,0x30987145023d9814,0x7714503097714502,0x1502319771503923,0x23e9871450b92387,0x871450ba23871450,0xa50237714502330d,0x37a77150232b7712,0x236145027a614502,0x14503095971443d0,0x3195971503923597,0x81450b9235981502,0x36a098145023e959,0x981450236a714502,0x392309714502dc30,0xe981502309197150,0x45023ca714502309,0x2322d7145db02371,0x23614506b2371450,0x140b0]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 226) (nx := stop_x_7) (decH stop_P_8 1099 [0xf0da0de91e952de9,0x47d52d546da1d25d,0xde9f0de952ea0de9,0xda0dd7de97be9a1,0xa1df0da1da0da1df,0x2da0d33d62ed933d,0x7ad90d913dd933d7,0x7d13d556d72d13d5,0xd972dd97ad93bd95,0x7a57a572de7dd9eb,0x5ed583d57a57a6a5,0xba67d583d512957a,0x2f7d5ba57a55b7a5,0xa926a9219d24c276,0xd217ed6ed2626202,0x10a90a90208ed219,0xa9ca010a90a90a90,0x4274c27d420106ca,0xccd4a944d22b2bb2,0x1aed9ed2424a9202,0x3d474c6420bed242,0x5945945964593470,0x9f1de1d593434594,0x3eb4eb47b4794547,0x82d252c1d82d3594,0x2d99502d282d2d1d,0x18d2382d5208d321,0x5d9ad4d2e959328d,0x21252d21266d10d3,0xdd7de910d9a2b52d,0xb9a02d7be1d02de1,0xd82e72e2b10d9a2,0x20d2bbbe9210d9a1,0x7e4dacd9a2e92ebb,0xc07d76d20daceaac,0xac09edac06ed77da,0xdf1de7dd920d7ea7,0xea720d12debf1d12,0x97d920dea7ea7ea7,0x19119162d86dced2,0x3762d73aa37aa9a7,0xa3cb762d7370cb2e,0x87859ba838d4298a,0x8786a8787ded862d,0x78786af7d8ba296a,0x7c2e29785b8786a8,0xaed097ed41ddcd9a,0x908d2edaa79a79a7,0xa7bb72b741d708d7,0xd79a79a741d79a79,0x8738d4298aacb741,0xd82b78bb7d2e841d,0x8789a87484299ac7,0xecd92d630d67685b,0x29dbed629d8ed22b,0xeda8d2b92d630d67,0xe2b92d18d7b18d63,0x630d6730d730d7e2,0xbba8dbb2b92d30d7,0xd42d6fc6cb62bf2e,0xcbb8d606b8d602fc,0x8d64ed78d42d6fc6,0xccbfccb42d28deb2,0x8d42dfccb6fc6cbf,0x5a0c0d069105907,0x5a0c0d0dd105905a,0x3e105901059015a0,0xdc0d595ad9d0c0d0,0x1fd0fd1fed0eed93,0xe8959093d093dc0d,0x5969890900906913,0x3591ed3593698969,0xffd296d34d25245d,0x3258d99548d234d3,0xe9eed1e94be9334d,0xde9390ce90ce9dc,0xce910de98950de95,0xce92a6d50d55d0cd,0xddc50d0cdc48de9d,0xdd943dd950d0c50,0xad96bd9fed0d98b9,0xdd96960dd960dd91,0xad943d60ddc43d20,0xdb6d60d90d6b90d1,0x60d58dd987d90d17,0xa09aa60d6b1a6b1a,0xdaa1a9a1aaa0fd1a,0x293aa1a0900daa00,0x3aa97d300dc6d2fd,0xa200d31a31a00d1a,0xfd20921a2ba26a21,0x283d821a26a1aba1,0xd81a23fdba2098,0xd19821a2ba24fd82,0xa3d5fd1631931990,0x1951979619c8d019,0x2bd6199919c8da3d,0xd1961999191dda3d,0xb9010b90b907fd6f,0x90a60a01b902dd10,0x5753b55fd095010b,0x9d57957957953579,0x7923e539d5795793,0xd16fdd2d15ba5795,0xe940d6a7b2b02de1,0x40d65d6a7bf4dd2d,0xd6a7ba7dd2d5d6d,0x6a7b48d02de1de94,0xbeb40d6a40d7b40d,0xd07fd22d05ebb1d7,0x7953b5795bb12df1,0xd57905d22dd95b1d,0x9b7d22d5e6db1d22,0x12df1dd95b1d7957,0x579579f0d5b1d58d,0x5798fd549d579579,0xba549d5795295129,0x90090090090095,0x2fdced190903dd09,0xd096060960639609,0x1d39cdd633911d4d,0x1d3936aa9a3aa391,0x11d399aaa9a5b391,0x1d09690900900939,0x5090090090090091,0xd096060960609529,0x2d39ddd6539a2d5d,0x6a3fdba38d6ba39a,0x39a2d396aba39a2d,0x9009033e69090090,0xfd4fdded5ed69390,0x69398]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 115 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[18,12,0,13,38,78,1,47,24,39,80,35,63,65,76,95],[97,99,23,43,54,84,46,53,83,85,98,115,117,119,120,167],[170,25,28,33,55,77,79,82,96,116,118,166,168,169,171,172],[278,320,321,29,64,66,67,100,114,240,243,48,81,165,236,237],[238,239,246,247,248,249,250,251,252,253,254,258,259,260,261,262],[267,268,269,270,271,272,273,274,275,276,277,282,283,284,285,286],[287,288,292,293,294,295,296,297,298,299,300,301,310,311,313,314],[315,316,322,323,324,325,333,334,335,336,337,341,342,343,234,235],[241,242,244,245,255,256,257,263,264,265,266,279,280,281,289,290],[291,302,303,304,305,306,307,308,309,312,317,318,319,326,327,328],[329,330,331,332,338,339,340,344,345,346,347,348]]
def stop_d_9 : List (List Nat) := decS stop_W 16 [0x50232971450234b7,0x2366145023c9714,0x2387145023f9714,0x30a7145025b37145,0x3714502793714502,0x7145023597714502,0x1503923614502309,0x450b923715023196,0x145023e971]
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 115) (nx := stop_x_8) (decH stop_P_9 646 [0x12a151fb1014c141,0x5c2afb141463d53d,0x52afb8c4c7c2a6c5,0x923a060b0241452a,0x3d73d0c269252526,0x3a40b41a3d93d1c8,0x92693abc0b1ac49c,0xbfc2ec693adccc16,0x2692693a10d00d0,0xd3dc3d0e901b3d04,0xd30d20d0e904e904,0x99e940e960d50d40,0x414d04d998f3de3d,0x99da90d880d70d9c,0xdd0dc0db0da0dda,0x9da11d01d8f0d99e,0x34d24d137b499da9,0x6fa3fa603144d0c3,0xbac47953527932b0,0x3792792b31d621d7,0x1d261d792b51d41d,0x4379232b81d63797,0x74d1c264d54d127b,0x1926a06fa2fa6021,0x7b470d6a41925252,0x1d192196aa1d691d,0x1d196ae1dd1dc1db,0x6a22d612d1902d2f,0xd84d0403c0219219,0xd3c21d080d3b0194,0x4d0a4d3b03b01091,0x4d0bb03b0101c4db,0xcbb1f4de4d04b08d,0xa1dbb31d090d4b0b,0x4b042d32d104b010,0x91ab920d05d1b910,0x93b91bb9f9a0deab,0xa1b1ea1011a1b1db,0x9ea52d149139f91c,0x1a31a72d1b1a62df,0xc8a13f91bf9ea82d,0xa09b0dc98aa930dc,0x5d15dc1d41d8a298,0x9c932da911c35d2,0x498b9b8b52d10929,0xa2d29a992d09c99b,0x5da9045dc2db2da9,0x929092909c9a905,0xca75d2909293965d,0x101cb95d85d14ab1,0x918915a1a5d4a14a,0x89c0d4aabcb40d1c,0xd2d1d1dab51d895a,0x3d89f2d5ae2d894a,0x5a895a894a13dcb0,0x99b8bc5db5d9a0c3,0x7d973490d5daa03c,0xd499aaa50ddc9a13,0xdaa1e1d9a37d97d0,0x2d9b8b137d974942,0xaa3733dd923d749d,0xec2c5c37d934943d,0xc61de0d7a60d5939,0x92d62d7a5939f1d2,0x7a397a593923de2d,0xba6cca5b39ca7a59,0x71df0d5bba8ba0fc,0xa2d72d5b08002dba,0xeb7c5b808033df2d,0x1d6be5d0eb000d,0x306b01f5d012deb3,0x6b05906b003db2d,0xa00a0116d06d0db,0xa010ddb8c59026d,0xa022ddb81d011d,0xa05943d13dc2d82d,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[63,77,38,164,76,234,235,236,237,238,239,240,241,242,243,244],[245,246,247,248,249]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [0x1450236]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decH stop_P_10 39 [0x1909212083247625,0x9695949010339429,0x3b94a9099189037,0x101]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17653236207982878754
def wit : Circuit := ⟨[⟨.and, [0,3]⟩, ⟨.or, [6,1]⟩, ⟨.and, [2,4]⟩, ⟨.or, [1,5]⟩, ⟨.and, [8,9]⟩, ⟨.and, [5,7]⟩, ⟨.or, [10,11]⟩, ⟨.not, [6]⟩, ⟨.or, [2,13]⟩, ⟨.not, [9]⟩, ⟨.and, [0,15]⟩, ⟨.or, [16,12]⟩, ⟨.and, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 35) (p3 := 43) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132949__k13

theorem PEqualNP.Outside.V_meta_132949__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132949__k13.upper, PEqualNP.Outside.V_meta_132949__k13.lower⟩
