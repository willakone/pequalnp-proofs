import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130916__k12

theorem engine_credit_reused_merged_V_meta_127589__k13_bchase : True := trivial

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xff000000ff000000ff000000ff00
def w7:=0xf000f000f000f000f000f000f000f000
def w8:=0xff00ff0000000000ff00ff00
def w9:=0xf000f000f000f000f000f000f000f00
def w10:=0xf000f000f000f000f000f000f000f0
def w11:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w12:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w13:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w14:=0x22222222222222222222222222222222
def w15:=0x33003300330033003300330033003300
def w16:=0x44444444444444444444444444444444
def w17:=0x50505050505050505050505050505050
def w18:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w19:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w20:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w21:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w22:=0xff00ff0000000000ff00ff0000000000
def w23:=0xffff00ff00000000ffff00ff00000000
def w24:=0x30303030303030303030303030303030
def w25:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w26:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w27:=0x55005500550055005500550055005500
def w28:=0x88888888888888888888888888888888
def w29:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w30:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w31:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w32:=0xfafafafafafafafafafafafafafafafa
def w33:=0xffccffccffccffccffccffccffccffcc
def w34:=0xffffffffff00ff00ffffffffff00ff00
def w35:=0xffff000000000000ffff00000000
def w36:=0xffffffff0000ff00ffffffff0000ff00
def w37:=0xffff0000ff000000ffff0000ff00
def w38:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w39:=0xee00ee00ee00ee00ee00ee00ee00ee
def w40:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w41:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w42:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w43:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w44:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w45:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w46:=0x30f030f030f030f030f030f030f030f0
def w47:=0x32323232323232323232323232323232
def w48:=0x33303330333033303330333033303330
def w49:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w50:=0x55445544554455445544554455445544
def w51:=0x55505550555055505550555055505550
def w52:=0x5f005f005f005f005f005f005f005f00
def w53:=0x70707070707070707070707070707070
def w54:=0x77007700770077007700770077007700
def w55:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w56:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w57:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w58:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w59:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w60:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w61:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w62:=0xbabababababababababababababababa
def w63:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w64:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w65:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w66:=0xcceecceecceecceecceecceecceeccee
def w67:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w68:=0xddccddccddccddccddccddccddccddcc
def w69:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w70:=0xecececececececececececececececec
def w71:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w72:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w73:=0xf050f050f050f050f050f050f050f050
def w74:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w75:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w76:=0xf300f300f300f300f300f300f300f300
def w77:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w78:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w79:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w80:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w81:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w82:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w83:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w84:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w85:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w86:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w87:=0x55555555550055005555555555005500
def w88:=0xffffff00ffffff00ffffff00ffffff00
def w89:=0xf0f0f0f000000000f0f0f0f00000000
def w90:=0xff00ff0000000000ff00ff00000000
def w91:=0xffffffffffff0000ffffffffffff0000
def w92:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w93:=0xf000f000ff00ff00f000f000ff00ff00
def w94:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w95:=0xf0f0f0f0f000f000f0f0f0f0f000f00
def w96:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w97:=0xcccccccccc00cc00cccccccccc00cc00
def w98:=0xff0fff0fff00ff00ff0fff0fff00ff00
def w99:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w100:=0xf0f0f0f000000000f0f0f0f000000000
def w101:=0xfffff000fffff000fffff000fffff000
def w102:=0xf0f0f0f000000000f0f0f0f0
def w103:=0xf0f00000f0f00000f0f00000f0f0
def w104:=0xff00f000ff00f000ff00f000ff00f000
def w105:=0xffff0000fffff0f0ffff0000fffff0f0
def w106:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w107:=0x440044004400440044004400440044
def w108:=0x500050005000500050005000500050
def w109:=0xc000c000c000c000c000c000c000c0
def w110:=0xff00ffff00ff0000ff00ffff00ff00
def w111:=0x2020202020202020202020202020202
def w112:=0x3000300030003000300030003000300
def w113:=0xa000a000a000a000a000a000a000a00
def w114:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w115:=0x22002200220022002200220022002200
def w116:=0x40404040404040404040404040404040
def w117:=0xffff0000ff000000ffff0000ff000000
def w118:=0xfffff0f000000000fffff0f000000000
def w119:=0xf0000000f0000000f0000000f00
def w120:=0xf0000000f0000000f0000000f000
def w121:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w122:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w123:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w124:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w125:=0x66666666666666666666666666666666
def w126:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w127:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w128:=0xff00000000000000ff00
def w129:=0xff00000000000000ff0000000000
def w130:=0xfff00000fff00000fff00000fff0
def w131:=0x44444444440044004444444444004400
def w132:=0xff000000ff00ff00ff000000ff00ff00
def w133:=0xff00ff000f000f00ff00ff000f000f00
def w134:=0xff00ff00f000f000ff00ff00f000f000
def w135:=0xffff0000ffffff00ffff0000ffffff00
def w136:=0xffffff0000000000ffffff0000000000
def w137:=0xfffff0f000000000fffff0f0
def w138:=0xffffff0000000000ffffff00
def w139:=0xff00000000000000ff00000000
def w140:=0xf0000000ff000000f0000000ff00
def w141:=0xf000ff00ff000000f000ff00ff00
def w142:=0xff0000000f000000ff0000000f00
def w143:=0xff0f0000ff000000ff0f0000ff00
def w144:=0xffff0000f0f00000ffff0000f0f0
def w145:=0xea00ea00ea00ea00ea00ea00ea00ea
def w146:=0xf000f0fff0fff000f000f0fff0fff0
def w147:=0xff000000ff000000ff000000ff0000
def w148:=0xff00f000ff00f000ff00f000ff00f0
def w149:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w150:=0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c
def w151:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c
def w152:=0xf000f00ff00ff000f000f00ff00ff00
def w153:=0xfff0fff000000000fff0fff00000000
def w154:=0x30703070307030703070307030703070
def w155:=0x32303230323032303230323032303230
def w156:=0x55405540554055405540554055405540
def w157:=0x57005700570057005700570057005700
def w158:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w159:=0x88c888c888c888c888c888c888c888c8
def w160:=0x8a888a888a888a888a888a888a888a88
def w161:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w162:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w163:=0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0
def w164:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0
def w165:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w166:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w167:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w168:=0xcc40cc40cc40cc40cc40cc40cc40cc40
def w169:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w170:=0xce00ce00ce00ce00ce00ce00ce00ce00
def w171:=0xcececececececececececececececece
def w172:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w173:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w174:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w175:=0xeceeeceeeceeeceeeceeeceeeceeecee
def w176:=0xeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeae
def w177:=0xeecceecceecceecceecceecceecceecc
def w178:=0xf030f030f030f030f030f030f030f030
def w179:=0xf040f040f040f040f040f040f040f040
def w180:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w181:=0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w182:=0xf200f200f200f200f200f200f200f200
def w183:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w184:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w185:=0xf500f500f500f500f500f500f500f500
def w186:=0xf8faf8faf8faf8faf8faf8faf8faf8fa
def w187:=0xfabafabafabafabafabafabafabafaba
def w188:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w189:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w190:=0xfdccfdccfdccfdccfdccfdccfdccfdcc
def w191:=0xfdf0fdf0fdf0fdf0fdf0fdf0fdf0fdf0
def w192:=0xff000000ff000000ff000000ff000000
def w193:=0xff0fff0f00000000ff0fff0f00000000
def w194:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w195:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w196:=0xff8cff8cff8cff8cff8cff8cff8cff8c
def w197:=0xffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0
def w198:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w199:=0xfff0fff000000000fff0fff000000000
def w200:=0xfff0fff0ff00ff00fff0fff0ff00ff00
def w201:=0xffff00ffffff0000ffff00ffffff0000
def w202:=0xffff0f0fffff0000ffff0f0fffff0000
def w203:=0xfffff000ffffff00fffff000ffffff00
def w204:=0xfffff0f0ffff0000fffff0f0ffff0000
def w205:=0xffffff00ffff0000ffffff00ffff0000
def w206:=0xfffffffff000f000fffffffff000f000
def w207:=0xfff0fff000000000fff0fff0
def w208:=0xf000000ff0000000f000000ff00
def w209:=0xf00ff00ff0000000f00ff00ff00
def w210:=0xf0f00000f0000000f0f00000f00
def w211:=0xf000f0f0f0f00000f000f0f0f0f0
def w212:=0xff000000f0000000ff000000f000
def w213:=0xff000000fff00000ff000000fff0
def w214:=0xff00f0f0fff00000ff00f0f0fff0
def w215:=0xfff00000ff000000fff00000ff00
def w216:=0xffff00000f000000ffff00000f00
def w217:=0xa000a000a000a000a000a000a000a
def w218:=0xc000c000c000c000c000c000c000c
def w219:=0x220022002200220022002200220022
def w220:=0x300030003000300030003000300030
def w221:=0x5a005a005a005a005a005a005a005a
def w222:=0x660066006600660066006600660066
def w223:=0x880088008800880088008800880088
def w224:=0xa000a000a000a000a000a000a000a0
def w225:=0xce00ce00ce00ce00ce00ce00ce00ce
def w226:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w227:=0xf200f200f200f200f200f200f200f2
def w228:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w229:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w230:=0xff00f0fffff0f000ff00f0fffff0f0
def w231:=0xff00ff00f000f000ff00ff00f000f0
def w232:=0xff00ff00ff000000ff00ff00ff0000
def w233:=0x30c030c030c030c030c030c030c030c
def w234:=0x3300330033003300330033003300330
def w235:=0x4040404040404040404040404040404
def w236:=0x5000500050005000500050005000500
def w237:=0x5500550055005500550055005500550
def w238:=0x6060606060606060606060606060606
def w239:=0x8080808080808080808080808080808
def w240:=0x8cc08cc08cc08cc08cc08cc08cc08cc
def w241:=0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e
def w242:=0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a
def w243:=0xaa00aa00aa00aa00aa00aa00aa00aa0
def w244:=0xafa0afa0afa0afa0afa0afa0afa0afa
def w245:=0xc000c000c000c000c000c000c000c00
def w246:=0xcc00cc00cc00cc00cc00cc00cc00cc0
def w247:=0xcee0cee0cee0cee0cee0cee0cee0cee
def w248:=0xeae0eae0eae0eae0eae0eae0eae0eae
def w249:=0xf040f040f040f040f040f040f040f04
def w250:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w251:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w252:=0xf0f0f0f00000f000f0f0f0f00000f00
def w253:=0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
def w254:=0xf0fff0f0000ff000f0fff0f0000ff00
def w255:=0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc
def w256:=0x10101010101010101010101010101010
def w257:=0x11001100110011001100110011001100
def w258:=0x11441144114411441144114411441144
def w259:=0x12121212121212121212121212121212
def w260:=0x20202020202020202020202020202020
def w261:=0x20f020f020f020f020f020f020f020f0
def w262:=0x22322232223222322232223222322232
def w263:=0x22882288228822882288228822882288
def w264:=0x22a222a222a222a222a222a222a222a2
def w265:=0x22ee22ee22ee22ee22ee22ee22ee22ee
def w266:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w267:=0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w268:=0x30003000300030003000300030003000
def w269:=0x30c030c030c030c030c030c030c030c0
def w270:=0x30fa30fa30fa30fa30fa30fa30fa30fa
def w271:=0x32ba32ba32ba32ba32ba32ba32ba32ba
def w272:=0x33103310331033103310331033103310
def w273:=0x33223322332233223322332233223322
def w274:=0x33323332333233323332333233323332
def w275:=0x33f033f033f033f033f033f033f033f0
def w276:=0x3f003f003f003f003f003f003f003f00
def w277:=0x44004400440044004400440044004400
def w278:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w279:=0x45444544454445444544454445444544
def w280:=0x48484848484848484848484848484848
def w281:=0x4c444c444c444c444c444c444c444c44
def w282:=0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w283:=0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e
def w284:=0x4f004f004f004f004f004f004f004f00
def w285:=0x50005000500050005000500050005000
def w286:=0x50f050f050f050f050f050f050f050f0
def w287:=0x51505150515051505150515051505150
def w288:=0x54545454545454545454545454545454
def w289:=0x55055505550055005505550555005500
def w290:=0x55545554555455545554555455545554
def w291:=0x5a005a005a005a005a005a005a005a00
def w292:=0x5d4c5d4c5d4c5d4c5d4c5d4c5d4c5d4c
def w293:=0x5f0c5f0c5f0c5f0c5f0c5f0c5f0c5f0c
def w294:=0x5f505f505f505f505f505f505f505f50
def w295:=0x60606060606060606060606060606060
def w296:=0x66006600660066006600660066006600
def w297:=0x70507050705070507050705070507050
def w298:=0x70f070f070f070f070f070f070f070f0
def w299:=0x72727272727272727272727272727272
def w300:=0x73007300730073007300730073007300
def w301:=0x75707570757075707570757075707570
def w302:=0x77307730773077307730773077307730
def w303:=0x77447744774477447744774477447744
def w304:=0x7f007f007f007f007f007f007f007f00
def w305:=0x80808080808080808080808080808080
def w306:=0x82828282828282828282828282828282
def w307:=0x88008800880088008800880088008800
def w308:=0x88448844884488448844884488448844
def w309:=0x88ee88ee88ee88ee88ee88ee88ee88ee
def w310:=0x8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa
def w311:=0x8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc
def w312:=0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e
def w313:=0xa000a000a000a000a000a000a000a000
def w314:=0xa050a050a050a050a050a050a050a050
def w315:=0xa0faa0faa0faa0faa0faa0faa0faa0fa
def w316:=0xa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aa
def w317:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w318:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w319:=0xaa80aa80aa80aa80aa80aa80aa80aa80
def w320:=0xaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8a
def w321:=0xaaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2
def w322:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w323:=0xaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae
def w324:=0xaabaaabaaabaaabaaabaaabaaabaaaba
def w325:=0xaaccaaccaaccaaccaaccaaccaaccaacc
def w326:=0xaaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0
def w327:=0xacacacacacacacacacacacacacacacac
def w328:=0xaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaa
def w329:=0xaf00af00af00af00af00af00af00af00
def w330:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w331:=0xb0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0
def w332:=0xb2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2
def w333:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w334:=0xbaaabaaabaaabaaabaaabaaabaaabaaa
def w335:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w336:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w337:=0xbebebebebebebebebebebebebebebebe
def w338:=0xc000c000c000c000c000c000c000c000
def w339:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w340:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w341:=0xc300c300c300c300c300c300c300c300
def w342:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w343:=0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0
def w344:=0xc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc
def w345:=0xcacacacacacacacacacacacacacacaca
def w346:=0xcc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4c
def w347:=0xccaaccaaccaaccaaccaaccaaccaaccaa
def w348:=0xccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4
def w349:=0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
def w350:=0xccceccceccceccceccceccceccceccce
def w351:=0xccecccecccecccecccecccecccecccec
def w352:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w353:=0xcdcccdcccdcccdcccdcccdcccdcccdcc
def w354:=0xcf0ccf0ccf0ccf0ccf0ccf0ccf0ccf0c
def w355:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0
def w356:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w357:=0xdcccdcccdcccdcccdcccdcccdcccdccc
def w358:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w359:=0xdd44dd44dd44dd44dd44dd44dd44dd44
def w360:=0xdd88dd88dd88dd88dd88dd88dd88dd88
def w361:=0xddeeddeeddeeddeeddeeddeeddeeddee
def w362:=0xdf00df00df00df00df00df00df00df00
def w363:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0
def w364:=0xe0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0
def w365:=0xe2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2
def w366:=0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def w367:=0xea00ea00ea00ea00ea00ea00ea00ea00
def w368:=0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w369:=0xeccceccceccceccceccceccceccceccc
def w370:=0xece0ece0ece0ece0ece0ece0ece0ece0
def w371:=0xee44ee44ee44ee44ee44ee44ee44ee44
def w372:=0xee88ee88ee88ee88ee88ee88ee88ee88
def w373:=0xeea0eea0eea0eea0eea0eea0eea0eea0
def w374:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w375:=0xf070f070f070f070f070f070f070f070
def w376:=0xf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aa
def w377:=0xf0d0f0d0f0d0f0d0f0d0f0d0f0d0f0d0
def w378:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
def w379:=0xf0f00ff0f0f00ff0f0f00ff0f0f00ff0
def w380:=0xf0f0f000ffffff00f0f0f000ffffff00
def w381:=0xf0f0f0f00000f000f0f0f0f00000f000
def w382:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w383:=0xf0f0f0f0ff00ff00f0f0f0f0ff00ff00
def w384:=0xf0f0fff00000ff00f0f0fff00000ff00
def w385:=0xf0f2f0f2f0f2f0f2f0f2f0f2f0f2f0f2
def w386:=0xf0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8
def w387:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w388:=0xf0fff0ff00000000f0fff0ff00000000
def w389:=0xf1f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0
def w390:=0xf330f330f330f330f330f330f330f330
def w391:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0
def w392:=0xf4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0
def w393:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w394:=0xf550f550f550f550f550f550f550f550
def w395:=0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0
def w396:=0xf5faf5faf5faf5faf5faf5faf5faf5fa
def w397:=0xf700f700f700f700f700f700f700f700
def w398:=0xf8c8f8c8f8c8f8c8f8c8f8c8f8c8f8c8
def w399:=0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0
def w400:=0xfa50fa50fa50fa50fa50fa50fa50fa50
def w401:=0xfa88fa88fa88fa88fa88fa88fa88fa88
def w402:=0xfaa0faa0faa0faa0faa0faa0faa0faa0
def w403:=0xfb00fb00fb00fb00fb00fb00fb00fb00
def w404:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w405:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w406:=0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def w407:=0xfcecfcecfcecfcecfcecfcecfcecfcec
def w408:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w409:=0xfe00fe00fe00fe00fe00fe00fe00fe00
def w410:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w411:=0xfefefefefefefefefefefefefefefefe
def w412:=0xff000f00ff000f00ff000f00ff000f00
def w413:=0xff00f000fffff0f0ff00f000fffff0f0
def w414:=0xff00ff0000000f00ff00ff0000000f00
def w415:=0xff00ff000000f000ff00ff000000f000
def w416:=0xff00ff00f0f0f0f0ff00ff00f0f0f0f0
def w417:=0xff00ff00ff000000ff00ff00ff000000
def w418:=0xff00ff00fff0fff0ff00ff00fff0fff0
def w419:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w420:=0xff00ffffff00ff00ff00ffffff00ff00
def w421:=0xff04ff04ff04ff04ff04ff04ff04ff04
def w422:=0xff08ff08ff08ff08ff08ff08ff08ff08
def w423:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w424:=0xff10ff10ff10ff10ff10ff10ff10ff10
def w425:=0xff20ff20ff20ff20ff20ff20ff20ff20
def w426:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w427:=0xff3cff3cff3cff3cff3cff3cff3cff3c
def w428:=0xff80ff80ff80ff80ff80ff80ff80ff80
def w429:=0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w430:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w431:=0xfff0fff000f000f0fff0fff000f000f0
def w432:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w433:=0xfffafffafffafffafffafffafffafffa
def w434:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w435:=0xffff00ff0000ff00ffff00ff0000ff00
def w436:=0xffff00fff0f000f0ffff00fff0f000f0
def w437:=0xffff00ffffff00f0ffff00ffffff00f0
def w438:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w439:=0xffff0f0f00000000ffff0f0f00000000
def w440:=0xffff0fff00000000ffff0fff00000000
def w441:=0xffff0fff00000f00ffff0fff00000f00
def w442:=0xfffff000fffff0f0fffff000fffff0f0
def w443:=0xfffff0f000ff00f0fffff0f000ff00f0
def w444:=0xfffff0f0ff00f000fffff0f0ff00f000
def w445:=0xfffff0ff00000000fffff0ff00000000
def w446:=0xfffff0ff0000f000fffff0ff0000f000
def w447:=0xfffff0fff0f0f0f0fffff0fff0f0f0f0
def w448:=0xffffff00f0f0f000ffffff00f0f0f000
def w449:=0xffffff00fffff000ffffff00fffff000
def w450:=0xffffff0fff00ff00ffffff0fff00ff00
def w451:=0xffffffff00000f00ffffffff00000f00
def w452:=0xffffffff0000f000ffffffff0000f000
def w453:=0xffffffff0000f0f0ffffffff0000f0f0
def w454:=0xffffffff00f000f0ffffffff00f000f0
def w455:=0xffffffff0f000f00ffffffff0f000f00
def w456:=0xffffffffffffff00ffffffffffffff00
def s1_T : Nat := 0xaa8aa000aa8aa000aa8aa000aa8aa
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,5,21)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,13,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (1,9))) (RN (RL (17,0)) (RL (11,27)))) (RN (RN (RL (5,0)) (RL (5,21))) (RL (19,21)))) (RN (RN (RN (RL (3,0)) (RL (17,27))) (RL (11,9))) (RN (RN (RL (11,2)) (RL (17,21))) (RL (13,9))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D3 : BTree StP := BL []
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := levelEmpty
noncomputable def s1_G4x0:=[([w1,w0,w2,w3,w4],[1,6,8,9,11,13,2,3,4,5,7,10,12])]
noncomputable def s1_D4:=(BL s1_G4x0)
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 48 (rfl)
def s2_T : Nat := 0x28a028a028a028a028a028a028a028a
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,10,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (1,0)) (RL (7,11))) (RL (9,0))) (RN (RL (7,2)) (RL (9,11)))) (RN (RN (RN (RL (3,0)) (RL (1,13))) (RL (1,5))) (RN (RL (1,8)) (RL (7,5))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w1,w0,w2,w3],[1,6,7,8,2,3,4,5,9,10])]
noncomputable def s2_D3:=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 5 (rfl)
def s3_T : Nat := 0x2e002e002e002e002e002e002e002e
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (1,0)) (RL (5,9))) (RL (2,6))) (RN (RL (2,0)) (RL (1,7)))) (RN (RN (RL (5,6)) (RL (2,10))) (RN (RL (1,4)) (RL (1,9))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w1,w0,w2,w3],[1,3,5,6,8,2,4,7,9])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (2,0))) (RN (RN (RL (5,6)) (RL (1,7))) (RL (1,4)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w1,w0,w2],[1,3,5,2,4,6])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0xac80ac80ac80ac80ac80ac80ac80ac8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,3,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s4_B s4_L rfl,mkSlice (w:=1) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s5_t : Tabs := (2,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (9,13)) (RL (3,1))) (RN (RL (6,4)) (RL (6,2)))) (RN (RN (RL (6,14)) (RL (3,2))) (RN (RL (9,8)) (RL (9,1))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w13,w0,w2,w3],[5,2,8,3,1]),([w12,w1,w2,w3],[4,1,7,6,2])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w1,w0,w2,w3],[9,10,7,1,3,2,8,4,0,5,6])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0x24e024e024e024e024e024e024e024e
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s6_t : Tabs := (2,9,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (2,0)) (RL (2,10))) (RL (1,5))) (RN (RL (9,11)) (RL (3,7)))) (RN (RN (RL (9,8)) (RL (3,11))) (RN (RL (6,7)) (RL (6,10))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w13,w1,w0,w3],[6,1,3,8,2]),([w12,w1,w0,w2],[2,4,7,5,1])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w1,w0,w2,w3],[10,11,3,4,2,5,1,9,7,0,6,8])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,11,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (1,0)) (RL (3,9))) (RL (4,0))) (RN (RN (RL (3,0)) (RL (1,9))) (RL (4,2)))) (RN (RN (RN (RL (1,2)) (RL (4,14))) (RL (4,12))) (RN (RL (11,14)) (RL (6,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w1,w0,w2,w3],[1,5,6,11,2,3,4,7,8,9,10])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 5 (rfl)
def s8_T : Nat := 0x3aacf8a03aacf8a03aacf8a03aacf8a
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,4,3,2]),(0x55555555555555555555555555555555,4,[3,1,2,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,3,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s7_B s7_L rfl,mkSlice (w:=0) s8_B s2_B s2_L rfl,mkSlice (w:=16) s8_B s4_B s4_L rfl,mkSlice (w:=2) s8_B s4_B s4_L rfl,mkSlice (w:=5) s8_B s4_B s4_L rfl,mkSlice (w:=4) s8_B s5_B s5_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (5,[])))) (RN (RN (RL (4,[])) (RL (5,[(2,0,2)]))) (RL (3,[]))))
def s8_t : Tabs := (7,21,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (7,5)) (RL (3,2))) (RL (7,6))) (RN (RN (RL (10,26)) (RL (8,16))) (RL (21,28)))) (RN (RN (RN (RL (24,28)) (RL (1,0))) (RL (25,27))) (RN (RL (21,20)) (RL (8,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (3,27))) (RL (24,16))) (RN (RL (10,2)) (RL (19,26)))) (RN (RN (RN (RL (21,5)) (RL (7,2))) (RL (24,26))) (RN (RL (19,27)) (RL (17,16)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w24,w0,w3,w11,w4],[5,4,9,7,8,13,1,10]),([w0,w2,w192,w11,w4],[11,2,1,7,6,3,10,18]),([w147,w0,w2,w11,w4],[11,7,6,3,1,8,13,2,4]),([w25,w24,w0,w3,w4],[4,5,9,7,10,6,8,1,3,2])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w0,w2,w3,w11,w4],[23,12,14,5,1,16,4,3,17,0,13,2,22,20]),([w25,w0,w2,w3,w4],[27,22,12,1,15,4,5,2,16,17,3,23,6,10,0]),([w24,w1,w0,w3,w4],[25,26,24,9,3,2,10,8,5,4,0,1]),([w1,w0,w2,w192,w3,w4],[7,11,1,2,3,9,6,23,22,8,5,21,4,0]),([w147,w1,w0,w2,w3,w4],[9,11,3,7,1,2,25,6,24,27,8,4,5,18,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w1,w0,w2,w3,w4],[28,19,22,23,15,25,12,1,24,26,5,0,4,2,3,14])]
noncomputable def s8_D6:=(BL s8_G6x0)
set_option maxHeartbeats 0 in theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0x2400240024002400240024002400240
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,24,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (9,1)) (RL (6,0))) (RL (9,3))) (RN (RN (RL (6,7)) (RL (6,8))) (RL (9,12)))) (RN (RN (RN (RL (6,14)) (RL (6,3))) (RL (9,0))) (RN (RN (RL (9,8)) (RL (6,13))) (RL (9,10))))) (RN (RN (RN (RN (RL (9,13)) (RL (6,15))) (RL (9,5))) (RN (RN (RL (9,11)) (RL (6,11))) (RL (6,12)))) (RN (RN (RN (RL (6,2)) (RL (6,5))) (RL (9,15))) (RN (RN (RL (6,4)) (RL (6,1))) (RL (6,10)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w1,w78,w84],[17,10,14,15,22]),([w0,w373,w2],[11,18,14,10,21]),([w55,w60,w2],[11,18,14,10,21]),([w12,w164,w2],[11,14,10,19,9]),([w42,w60,w2],[11,14,10,16,9])]
noncomputable def s9_G2x1:=[([w14,w2,w197],[17,10,14,15,9]),([w68,w2,w86],[10,19,9,11,14]),([w0,w77,w86],[10,19,21,11,16]),([w47,w2,w86],[17,10,18,15,9]),([w0,w2,w402],[10,16,9,11,18]),([w221,w13,w0],[10,19,16,1]),([w57,w60,w0],[10,16,9,18,11]),([w58,w2,w84],[17,10,14,15,9]),([w46,w60,w0],[10,16,9,14,11]),([w10,w243,w0],[10,16,9,5,11])]
noncomputable def s9_G2x2:=[([w155,w2,w11],[9,10,17,18,11]),([w48,w57,w1],[16,10,18,9,11]),([w1,w20,w427],[17,10,16,1]),([w1,w2,w390],[16,10,14,9]),([w45,w2,w84],[17,10,14,9]),([w1,w82,w84],[17,10,16,9]),([w46,w48,w1],[10,16,14,9]),([w48,w2,w80],[16,10,18,9,11]),([w10,w234,w1],[10,16,5,9,11])]
noncomputable def s9_G2x3:=[([w43,w0,w86],[10,17,15,18,22])]
noncomputable def s9_G2x4:=[([w248,w0,w3],[17,13,18,10,12]),([w315,w1,w0],[10,16,11,18]),([w270,w1,w0],[10,16,11,12,14]),([w40,w41,w0],[10,16,11,19]),([w40,w1,w81],[10,16,11,19]),([w17,w0,w170],[12,14,10,22,19]),([w108,w113,w0],[6,8,22]),([w17,w291,w0],[10,3,16,13]),([w314,w18,w0],[10,18,16,2]),([w149,w19,w3],[17,13,18,10,12]),([w61,w0,w67],[14,12,19,10,22]),([w61,w81,w3],[17,12,14,10]),([w45,w74,w3],[17,15,14,10,12])]
noncomputable def s9_G2x5:=[([w1,w406,w3],[17,12,16,10]),([w1,w19,w341],[16,12,3,10]),([w1,w74,w76],[16,12,14,10]),([w51,w0,w67],[12,14,10,16]),([w1,w65,w67],[14,12,16,10]),([w41,w65,w3],[17,13,16,10,12]),([w51,w81,w3],[12,19,10,16,13])]
noncomputable def s9_G2x6:=[([w52,w1,w63],[18,13,10,21,17]),([w17,w190,w3],[12,19,10,14,13]),([w55,w1,w75],[11,18,14,10,21]),([w0,w72,w75],[11,18,14,10,21]),([w12,w1,w186],[11,19,14,10,21]),([w9,w0,w176],[14,15,10,18,22])]
noncomputable def s9_G2x7:=[([w0,w71,w73],[10,18,14,15]),([w51,w52,w0],[10,16,13,18]),([w42,w1,w75],[11,14,10,16,23]),([w42,w44,w1],[10,16,23,9,14]),([w12,w233,w1],[10,4,16,9]),([w237,w9,w0],[10,16,6,18,23])]
noncomputable def s9_G2x8:=[([w302,w1,w2],[14,9,22,17,10]),([w58,w74,w3],[17,12,14,10]),([w48,w72,w2],[14,9,22,17,10])]
noncomputable def s9_G2x9:=[([w293,w1,w0],[16,10,13,9,17]),([w47,w73,w3],[17,13,18,10]),([w0,w73,w79],[13,16,10,18]),([w151,w0,w11],[10,9,17,18,22]),([w0,w75,w80],[10,16,11,18]),([w68,w73,w3],[15,19,10,14,12]),([w44,w55,w1],[14,9,10,18,22]),([w44,w0,w72],[14,9,10,18,22]),([w44,w0,w80],[16,10,23,9,17])]
noncomputable def s9_G2x10:=[([w1,w398,w3],[17,12,14,10]),([w54,w1,w74],[14,10,22,17,15]),([w14,w179,w3],[17,15,14,10,12]),([w52,w61,w0],[18,13,10,21,17]),([w1,w63,w67],[14,12,19,10,22]),([w41,w63,w3],[17,13,18,10,12]),([w0,w396,w11],[10,4,21,11,16]),([w157,w1,w19],[18,13,10,21,17]),([w9,w159,w1],[14,10,18,15,21])]
noncomputable def s9_G2x11:=[([w52,w1,w65],[16,10,13,23,17]),([w0,w394,w3],[13,19,21,10,16]),([w109,w112,w1],[7,5,21]),([w41,w0,w83],[17,9,16,10]),([w1,w81,w83],[17,9,16,10]),([w1,w0,w354],[14,9,16,10]),([w269,w15,w1],[10,14,16,2]),([w246,w9,w1],[10,16,23,6,14])]
noncomputable def s9_G2x12:=[([w62,w78,w3],[15,19,12,17]),([w1,w366,w3],[13,19,12,17]),([w50,w78,w3],[12,19,11,14,13]),([w47,w53,w3],[12,20,13,17]),([w58,w69,w3],[13,20,12,17]),([w332,w2,w3],[15,20,12,17]),([w14,w295,w3],[12,20,17,21,1]),([w49,w2,w79],[12,16,9,11,20]),([w292,w2,w3],[12,19,9,11,14]),([w49,w77,w3],[12,19,21,11,16])]
noncomputable def s9_G2x13:=[([w68,w2,w85],[9,20,21,11,14]),([w47,w2,w85],[9,17,13,18,11]),([w359,w2,w3],[15,20,21,9,14]),([w1,w70,w83],[13,9,17,16,22]),([w271,w2,w3],[17,13,18,9]),([w361,w2,w11],[9,4,11,14,10]),([w337,w20,w3],[17,12,19,1,22])]
noncomputable def s9_G2x14:=[([w0,w2,w401],[9,16,11,18,21]),([w16,w2,w182],[12,16,9,23,20]),([w64,w2,w79],[13,16,9,18]),([w66,w2,w80],[9,16,11,18,21]),([w156,w20,w3],[12,19,11,16,13]),([w50,w2,w76],[12,16,9,14]),([w62,w2,w76],[16,12,20,9,11]),([w62,w82,w3],[17,12,16,9]),([w50,w82,w3],[12,20,9,16,13]),([w15,w2,w187],[16,13,9,18,11])]
noncomputable def s9_G2x15:=[([w0,w77,w85],[9,20,10,11,16]),([w1,w69,w76],[16,12,20,9,11]),([w45,w69,w3],[17,13,18,9,12]),([w1,w370,w3],[13,12,17,16,22]),([w16,w191,w3],[12,20,9,16,15]),([w61,w70,w3],[13,19,12,17]),([w51,w70,w3],[12,19,13,21,16]),([w40,w56,w0],[11,19,16,12,21]),([w64,w77,w3],[13,20,9,16,12]),([w15,w163,w1],[16,9,18,13,21])]
noncomputable def s9_G2x16:=[([w53,w0,w79],[12,20,16,10,11]),([w312,w0,w3],[13,19,12,17]),([w53,w0,w71],[12,14,10,11,19]),([w301,w0,w3],[12,19,13,21,16]),([w53,w68,w3],[12,19,11,14,13]),([w39,w58,w2],[11,14,12,19,9]),([w238,w16,w3],[12,15,17,3,10]),([w13,w280,w3],[12,19,17,21,1]),([w154,w18,w0],[11,16,12,14,10]),([w306,w19,w3],[13,12,17,3,10])]
noncomputable def s9_G2x17:=[([w39,w1,w78],[11,19,14,12,21]),([w43,w49,w3],[12,19,15,17]),([w49,w71,w2],[11,14,12,19,9]),([w111,w116,w3],[3,1,24]),([w40,w1,w70],[11,19,16,12,21]),([w56,w63,w3],[13,19,12,17]),([w259,w17,w3],[12,13,17,3,10]),([w150,w18,w2],[11,14,12,16,9]),([w145,w1,w20],[11,19,16,12,21])]
noncomputable def s9_G2x18:=[([w13,w0,w196],[17,9,16,13,10]),([w46,w1,w66],[11,16,9,14,22]),([w57,w1,w66],[11,18,16,9,21]),([w57,w59,w0],[11,18,16,9,21]),([w56,w0,w83],[13,9,17,16,10]),([w56,w65,w3],[13,12,17,16,10]),([w46,w59,w0],[11,16,9,14,10]),([w10,w1,w175],[11,20,16,9,21]),([w10,w160,w0],[11,16,9,20,10])]
noncomputable def s9_G2x19:=[([w43,w0,w85],[17,9,18,13,10]),([w43,w64,w3],[17,13,18,9,12])]
noncomputable def s9_G2x20:=[([w309,w1,w2],[11,18,9,14]),([w54,w1,w69],[18,13,9,21,17]),([w39,w45,w2],[11,20,9,14]),([w222,w14,w2],[9,20,14,1]),([w13,w168,w3],[17,13,16,9,12]),([w66,w72,w2],[11,18,9,14]),([w42,w59,w2],[11,9,14,10,16])]
noncomputable def s9_G2x21:=[([w0,w372,w2],[11,18,9,14]),([w64,w71,w2],[9,18,14,15]),([w247,w1,w2],[11,9,14,22,16]),([w39,w1,w82],[9,16,11,20]),([w107,w115,w2],[2,4,23]),([w16,w296,w2],[9,3,14,15]),([w308,w18,w2],[9,18,14,2,21]),([w55,w59,w2],[11,18,9,14]),([w12,w263,w2],[11,9,14,10,4])]
noncomputable def s9_G2x22:=[([w50,w54,w2],[9,14,15,18]),([w54,w62,w2],[18,9,17,13,11]),([w258,w15,w2],[9,14,2,18,22])]
noncomputable def s9_D2:=(BN (BN (BN (BN (BL s9_G2x0) (BL s9_G2x1)) (BL s9_G2x2)) (BN (BN (BL s9_G2x3) (BN (BN (BL s9_G2x4) (BL s9_G2x5)) (BN (BL s9_G2x6) (BL s9_G2x7)))) (BN (BL s9_G2x8) (BN (BL s9_G2x9) (BN (BL s9_G2x10) (BL s9_G2x11)))))) (BN (BN (BL s9_G2x12) (BN (BL []) (BN (BN (BL s9_G2x13) (BL s9_G2x14)) (BL s9_G2x15)))) (BN (BN (BL s9_G2x16) (BL s9_G2x17)) (BN (BN (BL s9_G2x18) (BL s9_G2x19)) (BN (BN (BL s9_G2x20) (BL s9_G2x21)) (BL s9_G2x22))))))
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x1 : K true s9_T s9_t 1 s9_D1 s9_G2x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x2 : K true s9_T s9_t 1 s9_D1 s9_G2x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x3 : K true s9_T s9_t 1 s9_D1 s9_G2x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x4 : K true s9_T s9_t 1 s9_D1 s9_G2x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x5 : K true s9_T s9_t 1 s9_D1 s9_G2x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x6 : K true s9_T s9_t 1 s9_D1 s9_G2x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x7 : K true s9_T s9_t 1 s9_D1 s9_G2x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x8 : K true s9_T s9_t 1 s9_D1 s9_G2x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x9 : K true s9_T s9_t 1 s9_D1 s9_G2x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x10 : K true s9_T s9_t 1 s9_D1 s9_G2x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x11 : K true s9_T s9_t 1 s9_D1 s9_G2x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x12 : K true s9_T s9_t 1 s9_D1 s9_G2x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x13 : K true s9_T s9_t 1 s9_D1 s9_G2x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x14 : K true s9_T s9_t 1 s9_D1 s9_G2x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x15 : K true s9_T s9_t 1 s9_D1 s9_G2x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x16 : K true s9_T s9_t 1 s9_D1 s9_G2x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x17 : K true s9_T s9_t 1 s9_D1 s9_G2x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x18 : K true s9_T s9_t 1 s9_D1 s9_G2x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x19 : K true s9_T s9_t 1 s9_D1 s9_G2x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x20 : K true s9_T s9_t 1 s9_D1 s9_G2x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x21 : K true s9_T s9_t 1 s9_D1 s9_G2x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C2x22 : K true s9_T s9_t 1 s9_D1 s9_G2x22 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LN (LN (LN (LN (LL s9_B s9_W s9_I1 s9_C2x0) (LL s9_B s9_W s9_I1 s9_C2x1)) (LL s9_B s9_W s9_I1 s9_C2x2)) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x3) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x4) (LL s9_B s9_W s9_I1 s9_C2x5)) (LN (LL s9_B s9_W s9_I1 s9_C2x6) (LL s9_B s9_W s9_I1 s9_C2x7)))) (LN (LL s9_B s9_W s9_I1 s9_C2x8) (LN (LL s9_B s9_W s9_I1 s9_C2x9) (LN (LL s9_B s9_W s9_I1 s9_C2x10) (LL s9_B s9_W s9_I1 s9_C2x11)))))) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x12) (LN levelEmpty (LN (LN (LL s9_B s9_W s9_I1 s9_C2x13) (LL s9_B s9_W s9_I1 s9_C2x14)) (LL s9_B s9_W s9_I1 s9_C2x15)))) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x16) (LL s9_B s9_W s9_I1 s9_C2x17)) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x18) (LL s9_B s9_W s9_I1 s9_C2x19)) (LN (LN (LL s9_B s9_W s9_I1 s9_C2x20) (LL s9_B s9_W s9_I1 s9_C2x21)) (LL s9_B s9_W s9_I1 s9_C2x22))))))
noncomputable def s9_G3x0:=[([w0,w31,w2,w86],[10,18,19,0,8,9,15,13,11]),([w14,w167,w2,w3],[15,3,1,0,20,24,17,2,14]),([w14,w0,w2,w86],[19,10,18,1,15]),([w18,w0,w2,w86],[8,6,19,2,11]),([w1,w0,w2,w86],[8,6,4,10,3,1]),([w124,w0,w2,w3],[13,1,19,15,20,3,2,4,18,11]),([w47,w29,w2,w3],[15,3,13,17,0,20,9,2,18]),([w18,w0,w180,w2],[8,11,6,0,18,22,16,14,2]),([w122,w1,w2,w3],[12,3,17,15,20,1,4,2,9,14]),([w0,w2,w80,w21],[6,18,10,16,0,23,9,4,11])]
noncomputable def s9_G3x1:=[([w43,w29,w0,w3],[15,1,17,0,2,13,19,20,18]),([w27,w0,w2,w86],[6,10,19,0,15,13,3,9,18]),([w0,w2,w32,w86],[6,18,10,19,0,15,9,4,11]),([w25,w10,w13,w0],[5,1,6,8,22]),([w26,w1,w74,w3],[5,10,14,0,15,4,9,13,12])]
noncomputable def s9_G3x2:=[([w53,w56,w0,w3],[12,20,1,3,13]),([w29,w0,w71,w2],[15,11,14,0,20,18,2,22,19]),([w1,w0,w2,w197],[6,4,10,3,1,15,0]),([w10,w29,w18,w0],[5,2,6,8,22]),([w0,w2,w395,w3],[6,19,5,7,8,22,11]),([w13,w124,w0,w3],[1,3,4,13,19,0,2,17]),([w13,w0,w11,w21],[8,4,1,6,22]),([w1,w326,w0,w2],[3,1,18,6,8,22,10]),([w60,w30,w0,w2],[11,10,19,0,18,9,14,6,16]),([w60,w0,w7,w2],[5,11,3,10,16,0,14,2])]
noncomputable def s9_G3x3:=[([w52,w1,w70,w2],[23,7,1,3,6,4,17]),([w0,w73,w32,w3],[6,10,18,0,13,19,15,4,11]),([w225,w1,w0,w2],[11,5,3,1,10,4]),([w62,w0,w2,w84],[5,6,10,4,1,3,15]),([w48,w1,w30,w2],[17,10,3,14,9,0,6,18])]
noncomputable def s9_G3x4:=[([w1,w333,w2,w3],[15,6,8,17,3,1,24]),([w1,w69,w70,w3],[13,20,1,3,12]),([w40,w1,w0,w75],[11,19,6,8,10]),([w56,w0,w3,w21],[13,12,20,0,16,10,19,17,1]),([w45,w24,w2,w3],[15,18,9,0,20,12,17,2,14]),([w48,w1,w7,w2],[5,9,16,10,0,11,14,18,2])]
noncomputable def s9_G3x5:=[([w24,w54,w1,w2],[9,15,18,0,14,20,2,21,17]),([w39,w1,w2,w20],[11,20,14,1,12]),([w1,w0,w2,w425],[5,6,10,4,1,3,15]),([w1,w0,w2,w429],[8,9,4,10,3,1]),([w1,w2,w405,w3],[17,7,8,6,5,21,9]),([w44,w1,w0,w83],[5,7,9,17,10]),([w10,w56,w0,w3],[13,5,12,20,16]),([w15,w1,w2,w84],[5,7,17,2,9]),([w60,w65,w2,w3],[5,7,6,8,2,10,3])]
noncomputable def s9_G3x6:=[([w1,w69,w20,w3],[20,7,1,3,12]),([w1,w350,w2,w3],[5,7,6,2,4,9,3]),([w12,w1,w20,w21],[7,1,4,5,21]),([w48,w51,w2,w3],[5,7,6,8,2,10,3])]
noncomputable def s9_G3x7:=[([w13,w53,w0,w3],[20,6,3,1,13]),([w28,w1,w2,w84],[10,14,17,0,5,12,9,15,11]),([w1,w70,w2,w3],[20,7,6,4,3,1,12]),([w14,w1,w2,w84],[17,10,14,1,15]),([w1,w351,w2,w3],[20,6,2,4,1,3,15]),([w1,w0,w2,w84],[5,6,10,4,1,3,15]),([w56,w0,w67,w2],[23,6,3,1,19,4,7]),([w10,w24,w15,w1],[8,2,7,5,21])]
noncomputable def s9_G3x8:=[([w49,w1,w2,w86],[6,8,4,10,3,1]),([w1,w2,w407,w3],[20,7,6,4,1,14,12]),([w48,w27,w1,w2],[9,10,17,0,14,18,11,7,16]),([w62,w2,w20,w3],[20,7,1,3,12]),([w50,w2,w20,w3],[7,20,11,14,12]),([w1,w30,w2,w84],[5,10,9,14,0,15,13,12,3]),([w15,w1,w178,w2],[5,9,7,0,14,21,16,18,2])]
noncomputable def s9_G3x9:=[([w1,w0,w385,w3],[5,7,6,2,4,9,3]),([w52,w1,w0,w32],[10,3,4,18,13,0,7,17]),([w1,w0,w67,w32],[14,10,12,0,19,22,7,17,16]),([w1,w32,w81,w3],[12,10,14,0,7,13,19,17,16]),([w41,w17,w0,w3],[8,6,3,10,13]),([w27,w1,w0,w75],[10,4,3,11,18,0,7,14]),([w112,w1,w19,w3],[5,7,16,12,10,17,0]),([w24,w1,w2,w76],[5,9,12,16,0,20,2,14,11]),([w24,w1,w82,w3],[5,9,16,0,20,2,14,15,12]),([w44,w59,w0,w3],[4,2,24,6,3,7,18]),([w15,w1,w74,w3],[5,7,17,2,10]),([w114,w1,w0,w2],[1,3,10,16,15,5,6]),([w9,w51,w0,w3],[19,7,8,6,10]),([w9,w1,w65,w3],[5,7,17,6,10])]
noncomputable def s9_G3x10:=[([w44,w1,w0,w11],[4,10,17,9,18]),([w57,w1,w0,w21],[13,18,1,10,16,0,4,9]),([w44,w27,w1,w0],[10,9,17,0,16,18,22,7,14]),([w1,w0,w355,w3],[5,12,2,4,7,21,16]),([w9,w61,w0,w3],[19,7,17,15,10]),([w46,w1,w0,w21],[14,12,1,22,0,10,16,4,11]),([w275,w1,w0,w2],[3,1,14,7,5,10,21])]
noncomputable def s9_G3x11:=[([w1,w0,w377,w3],[5,6,2,4,10,3,15]),([w13,w49,w2,w3],[20,6,3,1,12]),([w113,w17,w0,w3],[8,6,16,13,10,19,0]),([w155,w1,w2,w3],[5,6,17,2,3,15,9,0]),([w122,w1,w20,w3],[3,1,4,24,0,19,2,17,12]),([w10,w1,w20,w33],[7,1,8,5,21]),([w44,w1,w0,w3],[4,2,17,6,3,7,18]),([w50,w0,w74,w3],[6,5,2,4,10,3,15]),([w12,w60,w0,w2],[11,5,10,19,14])]
noncomputable def s9_G3x12:=[([w56,w0,w2,w3],[20,6,4,7,3,1,13]),([w28,w1,w74,w3],[17,10,14,0,5,12,9,13,15]),([w111,w16,w2,w3],[3,1,20,15,12,17,0]),([w14,w1,w74,w3],[17,2,14,10,15]),([w10,w1,w70,w3],[13,20,12,8,16]),([w1,w63,w7,w3],[15,17,19,0,13,12,21,10,3]),([w9,w17,w27,w0],[7,3,8,6,22]),([w1,w0,w363,w3],[13,5,2,4,10,3]),([w151,w1,w0,w3],[4,2,17,6,3,18,0]),([w48,w1,w2,w11],[8,9,17,10,18]),([w10,w1,w66,w2],[11,20,9,8,16]),([w1,w0,w74,w3],[5,6,2,4,10,3,15]),([w1,w0,w404,w3],[17,7,4,2,5,21,10]),([w320,w0,w2,w3],[20,6,4,2,3,1]),([w44,w1,w0,w7],[17,9,3,16,10,0,2,18]),([w242,w0,w2,w3],[20,6,4,7,18,1,13]),([w10,w114,w1,w0],[5,6,10,16,1,0,3,15])]
noncomputable def s9_G3x13:=[([w44,w1,w30,w0],[4,10,3,23,0,18,14,9,6]),([w1,w30,w74,w3],[5,2,10,14,0,15,13,12,3]),([w10,w59,w0,w2],[11,5,9,20,16])]
noncomputable def s9_G3x14:=[([w52,w1,w19,w0],[18,13,10,3,17]),([w26,w52,w1,w0],[10,13,18,0,16,19,6,21,17]),([w1,w30,w0,w75],[11,10,19,0,18,14,6,16,21]),([w12,w1,w0,w75],[11,19,10,4,14]),([w55,w1,w2,w21],[15,14,18,0,10,21,9,11,4]),([w27,w60,w0,w2],[10,19,3,9,0,7,14,18,11]),([w109,w9,w1,w0],[7,5,10,16,14,9,0]),([w322,w0,w2,w3],[5,7,6,2,4,9,3]),([w48,w1,w2,w3],[5,7,6,17,2,3,9]),([w26,w1,w2,w84],[5,14,1,0,15,4,9,13,10]),([w0,w72,w2,w21],[15,18,14,0,9,22,10,11,4]),([w59,w0,w74,w3],[5,7,6,2,4,9,3]),([w9,w1,w94,w0],[5,10,7,0,16,21,14,18,6])]
noncomputable def s9_G3x15:=[([w1,w0,w7,w75],[11,19,3,10,16,0,14,2]),([w9,w1,w19,w30],[5,6,3,7,21]),([w15,w1,w19,w7],[5,2,3,7,21]),([w26,w1,w0,w67],[10,3,4,23,0,19,6,14,12]),([w26,w1,w81,w3],[10,14,4,13,0,19,6,17,12]),([w44,w50,w0,w3],[4,2,6,5,7,9,3]),([w12,w1,w2,w184],[7,14,5,0,10,21,9,11,4]),([w42,w1,w2,w21],[6,14,1,22,0,16,10,11,4])]
noncomputable def s9_G3x16:=[([w0,w31,w73,w3],[19,10,18,0,8,15,12,13,11]),([w14,w0,w73,w3],[19,2,18,10,15]),([w1,w0,w73,w3],[8,6,4,2,3,10]),([w29,w0,w77,w3],[11,16,5,13,19,0,20,2]),([w41,w0,w32,w3],[10,18,4,12,0,19,13,7,17]),([w40,w9,w1,w0],[7,19,6,8,10]),([w1,w0,w75,w11],[8,6,4,10,11]),([w1,w64,w73,w3],[8,6,4,2,3,10]),([w41,w0,w73,w3],[8,6,18,10,13])]
noncomputable def s9_G3x17:=[([w249,w1,w0,w3],[19,7,2,17,6,3,10]),([w1,w70,w3,w21],[13,12,20,0,19,21,16,17,1]),([w1,w66,w75,w3],[24,7,6,2,4,14,3])]
noncomputable def s9_G3x18:=[([w29,w0,w2,w79],[11,3,5,13,16,0,20,2]),([w244,w1,w0,w3],[4,2,19,10,6,8,22]),([w1,w0,w75,w3],[19,7,6,2,4,14,3]),([w17,w1,w0,w67],[12,14,10,3,19]),([w17,w1,w81,w3],[12,8,10,14,19]),([w18,w0,w73,w3],[8,6,19,2,10]),([w1,w64,w75,w3],[8,6,4,2,3,7,11]),([w9,w1,w0,w83],[5,7,17,6,10]),([w12,w48,w1,w2],[7,5,10,4,9]),([w1,w0,w186,w3],[19,7,2,4,14,3,0]),([w297,w1,w0,w3],[2,4,8,12,3,10])]
noncomputable def s9_G3x19:=[([w24,w1,w78,w3],[15,1,19,0,20,2,14,12,17]),([w17,w52,w1,w0],[10,3,6,8,13]),([w29,w68,w2,w3],[15,11,14,0,20,2,18,19,13]),([w9,w1,w63,w3],[19,15,17,6,10]),([w108,w9,w1,w0],[6,8,10,16,18,11,0]),([w1,w66,w73,w3],[8,6,4,2,3,7,11]),([w9,w1,w92,w0],[10,8,6,0,18,22,16,7,14])]
noncomputable def s9_G3x20:=[([w60,w0,w2,w3],[5,7,6,2,19,14,3]),([w17,w0,w185,w3],[6,19,8,0,13,22,10,12,3]),([w1,w19,w189,w3],[17,7,5,0,13,12,21,10,3]),([w24,w58,w2,w3],[15,1,3,0,20,2,14,12,17]),([w12,w44,w1,w0],[10,4,7,5,9]),([w164,w0,w2,w3],[5,7,2,19,14,3,0]),([w51,w0,w7,w3],[6,19,10,16,0,15,13,12,3]),([w1,w65,w7,w3],[17,6,2,16,10,0,13,3])]
noncomputable def s9_G3x21:=[([w1,w19,w0,w67],[7,5,10,3,12]),([w41,w19,w0,w3],[13,5,10,18,17]),([w1,w19,w81,w3],[7,5,10,3,12]),([w61,w0,w7,w3],[17,19,15,0,13,10,22,12,3]),([w41,w26,w0,w3],[13,18,10,0,19,12,17,6,16]),([w1,w74,w81,w3],[7,5,10,14,12])]
noncomputable def s9_G3x22:=[([w1,w0,w179,w3],[6,4,2,3,10,15,0]),([w294,w1,w0,w3],[2,4,13,8,6,16,22]),([w9,w0,w32,w11],[8,4,7,6,22]),([w40,w1,w0,w7],[11,19,2,10,16,0,3,12]),([w17,w18,w0,w7],[6,3,2,8,22]),([w0,w2,w188,w11],[8,18,6,0,10,9,4,22,11]),([w60,w0,w2,w11],[8,6,10,4,11])]
noncomputable def s9_G3x23:=[([w13,w0,w2,w85],[20,9,18,1,13]),([w283,w0,w2,w3],[7,5,15,19,3,1,24]),([w13,w64,w2,w3],[20,6,18,9,13]),([w27,w0,w73,w3],[6,19,10,18,0,15,13,3,12]),([w1,w0,w7,w83],[17,9,2,16,10,0,13,3]),([w12,w26,w9,w1],[4,6,7,5,21])]
noncomputable def s9_G3x24:=[([w53,w1,w0,w3],[2,4,8,12,3,1]),([w1,w0,w2,w428],[8,6,4,2,3,1]),([w1,w0,w2,w422],[5,9,2,4,1,3,15]),([w53,w1,w0,w85],[2,4,8,9,3,1]),([w53,w0,w31,w3],[19,1,12,20,0,13,10,8,11]),([w16,w2,w183,w3],[20,1,3,0,12,24,15,4,9]),([w49,w27,w2,w3],[20,12,19,0,15,9,11,13,3]),([w154,w1,w0,w3],[2,4,8,12,1,11,0]),([w12,w58,w2,w3],[15,5,12,19,14])]
noncomputable def s9_G3x25:=[([w17,w0,w71,w2],[15,14,11,3,19]),([w14,w49,w2,w3],[19,2,3,1,15]),([w16,w58,w2,w3],[12,4,1,3,15]),([w49,w2,w32,w3],[20,1,12,19,0,15,9,4,11]),([w1,w346,w2,w3],[8,6,4,2,3,1]),([w56,w0,w32,w3],[12,1,20,0,13,19,7,17,16]),([w40,w1,w0,w2],[11,5,3,1,2,8,12]),([w1,w348,w2,w3],[5,6,2,4,9,3,15]),([w108,w18,w0,w2],[6,8,10,18,16,11,0])]
noncomputable def s9_G3x26:=[([w53,w54,w1,w0],[1,3,2,4,15,8,7]),([w53,w18,w0,w3],[2,19,20,12,11]),([w17,w31,w20,w3],[7,8,1,3,24]),([w1,w19,w70,w3],[13,5,1,3,12]),([w24,w1,w63,w3],[15,1,19,0,13,8,10,12,17]),([w17,w124,w0,w3],[1,3,2,13,19,0,4,12]),([w1,w2,w391,w3],[5,12,6,8,7,21,14])]
noncomputable def s9_G3x27:=[([w16,w1,w78,w3],[12,4,1,3,15]),([w1,w0,w78,w85],[8,7,4,2,3,1,15]),([w1,w31,w78,w3],[12,1,3,0,7,15,19,17,14]),([w1,w0,w78,w3],[19,7,2,4,14,1,3]),([w1,w0,w386,w3],[19,6,2,4,1,3,15]),([w1,w0,w375,w3],[8,6,4,2,3,1]),([w1,w70,w2,w86],[8,6,4,7,3,1,13]),([w29,w1,w0,w83],[9,16,17,0,5,12,10,13,22]),([w29,w1,w65,w3],[17,9,16,0,5,12,10,15,13]),([w13,w1,w0,w83],[17,9,16,1,13]),([w13,w1,w65,w3],[17,6,16,9,13]),([w24,w61,w0,w3],[19,1,12,17,0,13,8,10,22]),([w58,w0,w2,w76],[5,7,2,22,14,1,3])]
noncomputable def s9_G3x28:=[([w49,w1,w2,w3],[6,8,4,12,3,1]),([w12,w1,w78,w3],[15,19,12,4,14]),([w58,w0,w2,w3],[5,7,2,19,14,1,3]),([w13,w28,w19,w3],[6,5,3,1,24]),([w49,w31,w2,w3],[12,1,19,0,8,9,20,13,11]),([w58,w31,w2,w3],[12,1,19,0,7,15,20,17,14]),([w40,w47,w1,w2],[1,3,5,6,8,13,2]),([w1,w0,w408,w3],[19,7,2,4,14,1,16]),([w150,w1,w2,w3],[6,8,4,12,1,11,0]),([w321,w0,w2,w3],[5,6,2,19,1,3,15]),([w24,w51,w0,w3],[19,11,16,0,13,8,10,12,15]),([w264,w0,w2,w3],[5,7,2,19,14,1,18])]
noncomputable def s9_G3x29:=[([w39,w26,w1,w2],[14,11,20,0,9,12,21,15,4]),([w111,w17,w0,w3],[3,1,19,13,12,17,0]),([w13,w26,w16,w3],[6,4,3,1,24]),([w319,w0,w2,w3],[20,6,19,2,3,7,11]),([w51,w0,w20,w3],[7,19,11,16,12]),([w1,w65,w20,w3],[7,5,16,1,12]),([w61,w0,w2,w83],[5,9,8,2,1,3,13])]
noncomputable def s9_G3x30:=[([w116,w1,w20,w3],[1,3,13,19,17,12,0]),([w17,w1,w70,w3],[12,8,1,3,13]),([w49,w18,w2,w3],[6,20,19,12,11]),([w17,w0,w171,w3],[19,1,3,0,12,24,13,8,10]),([w145,w1,w0,w2],[11,5,3,1,2,12,0]),([w1,w19,w20,w3],[7,5,1,3,12]),([w61,w0,w20,w3],[19,7,1,3,12]),([w1,w74,w20,w3],[7,5,1,14,12])]
noncomputable def s9_G3x31:=[([w1,w0,w2,w3],[5,6,2,4,1,3,15]),([w14,w16,w2,w3],[4,2,3,1,15]),([w14,w0,w2,w85],[4,2,18,1,9]),([w1,w0,w2,w397],[5,7,2,4,9,1,3]),([w45,w0,w2,w3],[5,7,2,4,9,1,18]),([w1,w0,w399,w3],[5,7,2,4,9,1,3]),([w0,w31,w2,w85],[2,18,9,20,0,8,13,11,10]),([w1,w64,w2,w3],[8,6,4,2,3,9]),([w1,w0,w2,w85],[8,9,4,2,3,1]),([w125,w1,w2,w3],[6,15,20,1,3,5,12,17,14]),([w125,w0,w2,w3],[5,15,20,1,3,6,13,19,11]),([w64,w31,w2,w3],[2,9,18,0,8,15,20,13,11]),([w45,w31,w2,w3],[2,9,18,0,7,12,20,17,14]),([w1,w0,w364,w3],[13,5,2,4,9,1,3]),([w111,w1,w19,w3],[3,1,17,13,12,19,0]),([w14,w125,w2,w3],[2,1,3,0,6,15,20,17,14]),([w16,w125,w2,w3],[2,1,3,0,5,15,20,12,9]),([w14,w64,w2,w3],[4,2,18,1,15]),([w45,w16,w2,w3],[4,2,3,9,15]),([w13,w17,w0,w3],[8,6,3,1,13]),([w41,w0,w2,w3],[5,7,6,4,18,1,17]),([w1,w369,w2,w3],[5,7,6,4,3,1,12]),([w282,w1,w2,w3],[6,5,4,12,3,1,15]),([w1,w63,w20,w3],[19,7,1,3,12]),([w274,w1,w2,w3],[5,6,17,2,3,1,15]),([w1,w357,w2,w3],[5,6,2,4,1,14,15]),([w311,w1,w2,w3],[6,8,5,4,2,1,11]),([w0,w177,w2,w11],[4,18,2,0,8,9,23,10,11]),([w1,w66,w2,w11],[8,9,4,2,11]),([w45,w64,w2,w3],[4,2,18,9,15]),([w57,w1,w68,w3],[2,4,5,6,8,1,11]),([w55,w1,w2,w33],[18,15,1,9,14,0,8,10]),([w1,w174,w20,w3],[12,1,3,0,7,24,19,17,16]),([w56,w19,w0,w3],[13,5,1,3,12]),([w0,w368,w2,w3],[6,8,5,4,2,1,11]),([w267,w0,w2,w3],[5,6,2,4,1,18,15]),([w42,w1,w2,w3],[6,8,5,4,12,1,11]),([w109,w15,w1,w2],[7,5,10,14,16,9,0]),([w165,w1,w19,w3],[17,1,3,0,5,12,10,24,13]),([w149,w0,w2,w3],[5,7,4,1,18,17,0]),([w290,w0,w2,w3],[6,5,2,4,11,3,15]),([w316,w0,w2,w3],[5,7,2,4,9,1,3]),([w12,w1,w2,w76],[7,5,12,4,9]),([w15,w62,w2,w3],[20,7,17,13,9]),([w334,w0,w2,w3],[5,6,13,4,1,3,15]),([w310,w0,w2,w3],[5,7,6,4,3,1,12]),([w0,w72,w82,w3],[7,5,2,4,9,1,8]),([w0,w72,w2,w33],[18,2,9,14,0,8,22,11,10]),([w12,w1,w82,w3],[7,5,12,4,9]),([w15,w50,w2,w3],[20,7,4,2,9]),([w41,w42,w2,w3],[5,7,6,8,4,10,1]),([w114,w1,w0,w3],[5,6,10,16,19,13,12,17,3,1,15]),([w51,w65,w2,w3],[6,8,5,2,9,3,13]),([w281,w1,w2,w3],[6,8,4,12,3,9])]
noncomputable def s9_G3x32:=[([w55,w1,w2,w3],[15,5,2,4,9,1,8]),([w54,w1,w19,w2],[18,15,9,3,17]),([w0,w71,w2,w11],[15,8,4,2,11]),([w0,w72,w2,w3],[15,8,5,4,2,1,11]),([w1,w31,w2,w76],[16,9,12,0,7,20,23,17,14]),([w265,w1,w2,w3],[8,6,20,9,2,4,23]),([w1,w31,w82,w3],[12,9,16,0,7,15,20,17,14]),([w115,w0,w2,w11],[4,2,14,9,11,18,0]),([w107,w14,w2,w3],[2,4,15,20,14,9,0]),([w1,w0,w2,w403],[5,6,2,16,1,3,20]),([w1,w0,w392,w3],[5,6,2,4,1,16,20]),([w16,w1,w2,w76],[12,16,9,3,20]),([w16,w1,w82,w3],[12,4,9,16,20]),([w29,w1,w63,w3],[17,1,13,19,0,5,12,10,21]),([w13,w1,w63,w3],[17,6,3,1,13]),([w1,w344,w2,w3],[15,5,2,4,9,1,3]),([w113,w0,w2,w11],[8,6,16,10,11,18,0]),([w240,w1,w2,w3],[15,5,12,4,9,1,8]),([w18,w0,w2,w11],[8,6,4,2,11]),([w59,w0,w2,w11],[8,9,4,2,11]),([w1,w0,w2,w76],[5,7,2,16,9,1,3]),([w1,w0,w82,w3],[5,7,2,4,9,1,16]),([w328,w0,w2,w3],[5,15,2,4,1,3,20]),([w42,w1,w2,w76],[7,5,12,16,9]),([w12,w45,w2,w3],[15,5,2,4,9]),([w45,w0,w82,w3],[5,7,2,4,9,1,22]),([w42,w1,w2,w33],[16,12,1,23,0,9,14,8,11])]
noncomputable def s9_G3x33:=[([w0,w371,w2,w3],[7,5,15,4,2,23,18]),([w1,w66,w2,w3],[20,7,6,2,4,9,3]),([w1,w0,w69,w71],[5,6,2,4,1,3,15]),([w47,w62,w2,w3],[17,13,3,1,15]),([w10,w113,w1,w0],[6,8,16,10,18,11,0]),([w57,w18,w1,w0],[16,2,8,6,11]),([w46,w18,w1,w0],[16,2,14,12,11]),([w1,w68,w77,w3],[5,6,2,4,1,21,20]),([w50,w68,w2,w3],[2,4,11,14,15]),([w109,w1,w20,w3],[7,5,12,17,16,10,0]),([w241,w1,w0,w3],[4,2,17,6,16,1]),([w9,w0,w2,w80],[8,6,18,7,10]),([w10,w162,w1,w0],[16,6,8,0,10,22,11,5,9]),([w1,w175,w2,w3],[20,7,6,4,3,12,9,0])]
noncomputable def s9_G3x34:=[([w18,w0,w2,w85],[20,6,4,2,11]),([w59,w0,w2,w3],[20,6,4,2,3,7,11]),([w59,w0,w2,w85],[20,9,4,2,11]),([w43,w28,w0,w3],[13,3,15,17,0,19,10,6,18]),([w43,w16,w0,w3],[13,4,1,3,15]),([w15,w1,w69,w3],[20,13,17,2,9]),([w43,w1,w0,w3],[4,2,17,6,3,1]),([w227,w1,w0,w2],[11,5,3,1,9,8]),([w115,w16,w2,w3],[4,2,14,15,9,20,0]),([w47,w1,w2,w79],[5,6,21,2,3,1,20]),([w272,w1,w2,w3],[20,7,6,17,2,3,9]),([w18,w64,w2,w3],[20,6,4,2,9]),([w1,w0,w20,w83],[5,7,1,16,9]),([w163,w1,w0,w3],[13,5,4,2,9,1,0]),([w15,w0,w2,w80],[16,13,18,7,9]),([w160,w0,w2,w3],[20,6,4,7,3,13,11,0])]
noncomputable def s9_G3x35:=[([w54,w1,w2,w33],[18,2,15,0,14,9,1,20,17]),([w28,w68,w2,w3],[2,11,14,0,6,19,18,20,13]),([w28,w62,w2,w3],[13,1,17,0,5,12,9,15,20]),([w303,w1,w2,w3],[6,8,15,4,2,14,23]),([w1,w0,w2,w409],[5,6,2,4,1,3,15]),([w1,w0,w2,w424],[5,6,2,4,1,3,15]),([w1,w68,w2,w3],[5,6,2,4,1,14,15]),([w14,w62,w2,w3],[17,2,3,1,15]),([w14,w50,w2,w3],[4,2,14,1,15]),([w16,w32,w20,w3],[7,4,1,3,24]),([w16,w68,w2,w3],[2,4,11,3,15]),([w49,w58,w2,w3],[12,19,1,3,15]),([w1,w353,w2,w3],[5,6,2,4,1,3,15]),([w18,w0,w2,w80],[8,6,16,2,11]),([w25,w0,w2,w80],[13,16,1,11,18,0,9,5]),([w1,w2,w20,w84],[7,5,1,14,10]),([w10,w112,w1,w0],[7,5,16,10,14,9,0]),([w24,w1,w65,w3],[16,9,2,15,0,13,8,17,12]),([w46,w15,w1,w0],[16,2,5,7,9])]
noncomputable def s9_G3x36:=[([w28,w0,w2,w79],[13,11,16,0,6,19,18,23,20]),([w0,w360,w2,w3],[20,5,7,2,4,23,11]),([w43,w0,w3,w11],[17,15,13,4,18]),([w1,w0,w2,w182],[5,2,16,1,3,20,0]),([w16,w173,w2,w3],[20,2,4,0,15,23,9,12,3]),([w16,w0,w2,w79],[13,16,11,3,20]),([w26,w1,w70,w3],[13,1,20,0,19,6,16,12,17]),([w10,w52,w1,w0],[13,5,6,8,10]),([w0,w2,w400,w3],[13,8,7,5,6,22,18]),([w1,w0,w2,w79],[5,6,2,16,1,3,20]),([w123,w0,w2,w3],[11,2,4,20,15,18,19,13,1,3]),([w25,w0,w77,w3],[13,4,5,21,0,20,1,11,16]),([w121,w1,w2,w3],[4,14,2,20,15,9,12,17,3,1]),([w10,w9,w1,w0],[7,5,6,8,10])]
noncomputable def s9_G3x37:=[([w298,w1,w0,w3],[2,4,5,12,1,3,15]),([w28,w1,w69,w3],[17,1,13,20,0,5,12,9,21]),([w47,w28,w2,w3],[13,1,17,0,6,15,20,19,18]),([w50,w28,w2,w3],[2,11,14,0,5,15,20,12,9]),([w14,w1,w69,w3],[17,2,3,1,13]),([w15,w31,w2,w11],[8,7,4,2,23]),([w47,w1,w2,w3],[5,6,17,2,3,1,15]),([w1,w0,w69,w3],[13,5,2,4,9,1,3]),([w62,w0,w2,w3],[5,6,13,4,1,3,15]),([w50,w0,w2,w3],[6,5,2,4,11,3,15]),([w1,w0,w378,w3],[5,6,2,4,1,3,15]),([w251,w1,w0,w3],[4,2,17,6,3,1]),([w1,w0,w389,w3],[5,6,2,4,1,3,15]),([w261,w1,w0,w3],[13,5,4,12,8,10,1]),([w47,w16,w2,w3],[4,13,3,1,15]),([w57,w1,w0,w3],[13,5,4,2,9,1,8]),([w124,w1,w0,w3],[4,2,13,19,9,1,3]),([w25,w0,w2,w79],[13,16,5,11,18,0,20,1]),([w13,w0,w3,w195],[8,13,6,0,16,22,19,17,1]),([w13,w51,w0,w3],[8,6,16,1,13]),([w55,w1,w77,w3],[6,8,5,4,2,1,11]),([w46,w1,w0,w3],[2,4,5,12,8,1,11]),([w122,w1,w0,w3],[12,4,2,17,3,1]),([w24,w1,w0,w83],[16,1,2,15,0,13,8,17,9]),([w324,w0,w2,w3],[5,6,2,4,1,3,15]),([w10,w1,w0,w67],[7,5,12,8,10]),([w46,w1,w0,w67],[7,5,12,14,10]),([w2,w80,w81,w3],[7,5,4,6,8,10,1]),([w10,w41,w0,w3],[13,5,6,8,10]),([w10,w1,w81,w3],[7,5,12,8,10]),([w262,w1,w2,w3],[5,6,17,2,14,1,15]),([w279,w0,w2,w3],[6,5,13,4,11,3,15])]
noncomputable def s9_G3x38:=[([w27,w0,w2,w85],[9,2,20,0,15,13,3,10,18]),([w0,w2,w32,w85],[9,18,20,0,15,4,10,13,11]),([w28,w0,w77,w3],[13,11,16,0,6,19,18,20,15]),([w1,w30,w69,w3],[13,17,20,0,15,12,3,21,9]),([w43,w1,w0,w71],[4,2,21,6,3,1]),([w1,w0,w191,w3],[5,2,4,1,16,20,0]),([w13,w116,w0,w3],[3,1,12,19,13,17,0]),([w16,w0,w77,w3],[13,4,11,16,20]),([w29,w61,w0,w3],[15,1,17,0,5,12,10,13,19]),([w64,w2,w32,w3],[20,9,18,0,13,12,15,4,11]),([w25,w47,w2,w3],[15,13,17,0,20,19,1,18,11]),([w1,w0,w77,w3],[5,6,2,4,1,16,20]),([w13,w161,w0,w3],[13,3,1,0,19,24,17,6,16]),([w13,w0,w73,w3],[8,6,18,1,13]),([w13,w61,w0,w3],[17,6,3,1,13]),([w123,w0,w2,w11],[2,4,1,11,18,0,9,3]),([w27,w64,w2,w3],[20,2,9,18,0,15,13,3,12]),([w25,w68,w2,w3],[15,2,4,0,20,19,1,11,14]),([w57,w1,w0,w33],[13,16,18,0,9,21,10,11,8]),([w62,w30,w2,w3],[20,13,17,0,15,9,11,12,3]),([w46,w0,w72,w3],[12,8,4,2,5,1,11]),([w46,w1,w0,w33],[2,16,1,23,0,14,9,11,8]),([w50,w30,w2,w3],[20,2,9,14,0,15,13,12,3]),([w10,w1,w0,w172],[7,16,5,0,9,21,10,11,8])]
noncomputable def s9_G3x39:=[([w1,w19,w78,w3],[15,5,1,3,12]),([w1,w78,w3,w33],[19,12,15,0,20,21,14,17,1]),([w27,w53,w0,w3],[19,12,20,0,13,15,3,10,11]),([w47,w17,w2,w3],[15,8,1,3,13]),([w1,w0,w2,w83],[5,9,8,2,1,3,13]),([w26,w56,w0,w3],[13,1,3,0,19,6,16,12,17]),([w48,w1,w2,w84],[5,7,10,17,9]),([w10,w48,w1,w2],[9,8,7,5,10])]
noncomputable def s9_G3x40:=[([w54,w1,w0,w78],[22,7,1,3,2,4]),([w53,w0,w32,w3],[12,1,20,0,19,13,4,15,11]),([w40,w29,w1,w0],[16,1,2,11,19,0,5,12]),([w51,w29,w0,w3],[11,16,2,13,19,0,5,12]),([w40,w13,w1,w0],[1,16,8,6,11]),([w1,w349,w2,w3],[5,6,8,2,1,3,13]),([w1,w168,w2,w3],[8,6,2,3,9,13,0]),([w56,w0,w2,w84],[5,7,6,4,3,1,12])]
noncomputable def s9_G3x41:=[([w1,w63,w2,w3],[15,5,2,8,1,3,12]),([w14,w116,w2,w3],[3,1,12,20,15,17,0]),([w14,w29,w19,w3],[2,5,3,1,24]),([w1,w70,w32,w3],[12,3,13,19,0,7,17,10,16]),([w1,w327,w0,w3],[13,2,4,17,3,1,24]),([w1,w345,w0,w3],[4,2,19,12,1,3,24]),([w0,w176,w2,w3],[15,8,5,2,1,13,11,0])]
noncomputable def s9_G3x42:=[([w14,w53,w0,w3],[19,2,3,1,12]),([w13,w0,w2,w86],[8,6,18,1,10]),([w49,w52,w1,w2],[1,3,6,8,13,4,7]),([w122,w1,w19,w3],[3,1,2,24,0,13,4,17,12]),([w26,w62,w2,w3],[20,1,12,17,0,15,4,9,11]),([w26,w50,w2,w3],[20,11,14,0,15,4,9,12,13])]
noncomputable def s9_G3x43:=[([w26,w1,w69,w3],[13,1,20,0,15,4,9,12,17]),([w14,w24,w17,w3],[2,8,3,1,24]),([w60,w0,w2,w86],[8,6,19,10,11]),([w1,w63,w2,w79],[5,6,8,2,1,3,13]),([w108,w13,w0,w3],[6,8,13,19,16,10,0]),([w58,w19,w2,w3],[15,5,1,3,12]),([w58,w2,w3,w33],[19,15,12,0,14,9,20,17,1]),([w10,w44,w1,w0],[7,5,9,8,10])]
noncomputable def s9_G3x44:=[([w16,w54,w1,w2],[9,3,2,4,15]),([w25,w43,w0,w3],[13,15,17,0,19,20,1,18,22]),([w43,w61,w0,w3],[17,15,3,1,13]),([w1,w0,w2,w421],[5,6,8,2,1,3,13]),([w107,w15,w1,w2],[2,4,9,14,18,11,0]),([w40,w1,w0,w20],[11,19,16,1,12]),([w40,w1,w63,w2],[11,5,3,1,2,8,12]),([w0,w2,w79,w80],[13,16,8,6,11]),([w1,w0,w2,w196],[8,9,2,3,1,13,0]),([w123,w18,w0,w2],[2,4,3,11,18,0,1,14]),([w25,w57,w1,w0],[16,2,1,11,18,0,5,9]),([w25,w46,w1,w0],[16,12,14,0,10,5,9,22,11]),([w1,w20,w3,w198],[5,12,7,0,19,21,16,17,1]),([w12,w112,w1,w2],[7,5,14,9,16,10,0]),([w12,w15,w1,w2],[7,5,2,4,9]),([w42,w9,w1,w2],[14,6,5,7,10]),([w10,w60,w0,w2],[11,5,6,8,10])]
noncomputable def s9_G3x45:=[([w12,w54,w1,w2],[15,5,2,4,9]),([w39,w1,w0,w69],[11,5,3,1,2,4]),([w14,w2,w11,w33],[4,8,1,2,23]),([w1,w2,w190,w3],[4,5,6,1,14,15,12,0]),([w0,w2,w187,w3],[13,4,6,5,1,15,11,0]),([w12,w121,w1,w2],[4,2,1,23,0,3,9,14,11]),([w42,w15,w1,w2],[7,5,2,16,9]),([w9,w114,w1,w0],[5,6,16,10,3,0,1,15])]
noncomputable def s9_G3x46:=[([w304,w1,w0,w2],[18,1,3,6,2,4,15]),([w54,w1,w0,w2],[18,7,1,3,2,4]),([w54,w1,w31,w2],[9,2,3,0,18,14,7,22,17]),([w229,w1,w0,w2],[11,5,3,1,2,4]),([w1,w0,w374,w2],[14,6,3,1,19,4,2]),([w1,w0,w362,w2],[5,7,6,1,3,4,12]),([w14,w2,w3,w194],[4,15,2,0,14,23,20,17,1]),([w284,w1,w0,w2],[18,7,1,3,14,6]),([w52,w1,w0,w2],[18,7,1,3,6,4,17]),([w123,w1,w0,w2],[11,1,3,18,2,4]),([w27,w1,w66,w2],[9,4,3,11,18,0,7,10]),([w15,w55,w1,w2],[18,7,4,2,9]),([w27,w59,w0,w2],[9,20,3,11,18,0,7,16]),([w1,w0,w67,w2],[14,6,3,1,19,4,7]),([w156,w0,w2,w3],[6,5,2,11,3,15,13,0]),([w157,w1,w0,w2],[18,7,1,3,4,17,0]),([w15,w0,w72,w2],[18,7,4,2,9]),([w45,w2,w3,w33],[4,15,14,9,0,12,20,17,1]),([w121,w1,w0,w2],[1,3,9,14,13,4,2]),([w15,w1,w166,w2],[9,4,2,0,18,23,14,7,16])]
noncomputable def s9_G3x47:=[([w54,w55,w1,w2],[18,15,4,2,9]),([w299,w0,w2,w3],[5,7,20,13,1,3,24]),([w39,w15,w1,w2],[7,20,2,4,9]),([w300,w1,w0,w2],[18,7,1,3,2,16]),([w9,w55,w1,w2],[14,6,18,15,10]),([w51,w0,w77,w3],[6,8,16,11,13]),([w1,w2,w76,w33],[16,5,12,0,14,9,20,17,1]),([w9,w0,w72,w2],[14,15,18,7,10]),([w1,w82,w3,w33],[4,5,12,0,16,9,20,17,1]),([w255,w1,w0,w2],[1,3,9,5,7,16,21])]
noncomputable def s9_G3x48:=[([w39,w1,w30,w2],[11,2,20,0,9,14,3,15,12]),([w12,w115,w1,w2],[2,4,14,9,18,11,0]),([w1,w331,w0,w3],[4,2,5,6,8,1,11]),([w107,w18,w0,w2],[2,4,9,18,14,11,0]),([w16,w18,w30,w2],[3,6,2,4,23]),([w52,w57,w1,w0],[18,13,8,6,10]),([w47,w2,w3,w11],[17,13,8,15,18]),([w0,w2,w80,w3],[13,4,6,8,5,1,11]),([w55,w18,w1,w2],[14,6,4,2,11]),([w1,w325,w0,w2],[3,1,18,9,2,4,23]),([w68,w2,w3,w11],[15,8,4,2,11]),([w1,w347,w0,w2],[11,1,3,14,4,2,23]),([w1,w0,w376,w2],[11,8,1,3,6,22,16]),([w25,w42,w1,w2],[14,12,16,0,9,5,10,23,11]),([w9,w57,w1,w0],[18,7,8,6,10]),([w1,w0,w367,w2],[14,6,3,1,16,2]),([w1,w2,w81,w3],[4,7,5,6,1,14,12]),([w45,w46,w0,w3],[4,2,5,7,9,1,8]),([w9,w46,w1,w0],[5,7,14,6,10]),([w12,w59,w0,w2],[11,5,2,4,9]),([w59,w0,w7,w2],[11,9,20,0,18,10,16,14,2]),([w15,w121,w1,w2],[4,2,3,14,9,0,1,18]),([w12,w158,w1,w2],[14,2,4,0,9,23,11,5,10]),([w42,w2,w80,w3],[12,4,6,8,5,1,11]),([w41,w2,w81,w3],[4,7,5,6,1,23,17])]
noncomputable def s9_G3x49:=[([w1,w63,w78,w3],[15,19,1,3,12]),([w39,w28,w1,w2],[14,2,1,0,9,11,5,12,20]),([w28,w0,w71,w2],[11,2,3,0,6,18,19,14,21]),([w12,w28,w18,w2],[5,6,2,4,23]),([w39,w14,w1,w2],[1,14,4,2,11]),([w16,w0,w71,w2],[11,3,2,4,15]),([w39,w1,w0,w2],[11,5,3,1,2,4]),([w0,w71,w72,w2],[15,14,4,2,11]),([w1,w0,w71,w2],[14,6,3,1,19,4,2]),([w25,w12,w14,w2],[5,1,2,4,23]),([w15,w16,w27,w2],[7,3,4,2,23]),([w52,w1,w0,w21],[13,18,4,16,10,0,1,17]),([w0,w2,w79,w11],[13,4,8,6,11]),([w40,w24,w1,w0],[16,11,19,0,10,12,21,13,8]),([w1,w0,w170,w2],[14,6,3,1,19,4,0]),([w17,w68,w2,w3],[15,8,14,11,19]),([w18,w169,w0,w2],[11,4,2,0,18,23,14,6,16]),([w18,w0,w72,w2],[14,6,4,2,11]),([w42,w18,w1,w2],[14,6,16,12,11]),([w1,w30,w66,w2],[11,20,3,9,14,0,6,16]),([w12,w1,w66,w2],[11,5,2,4,9]),([w1,w66,w7,w2],[11,9,20,0,18,14,16,21,2]),([w25,w55,w1,w2],[14,2,1,11,18,0,5,21]),([w25,w0,w72,w2],[15,14,1,11,18,0,5,10]),([w55,w57,w1,w3],[2,4,13,5,9,1,8]),([w15,w57,w1,w0],[16,2,18,13,9]),([w0,w2,w410,w3],[13,4,15,8,5,1,11]),([w58,w0,w2,w83],[5,7,2,8,1,3,12]),([w62,w0,w67,w2],[5,7,6,1,3,4,12]),([w1,w0,w67,w21],[14,12,4,16,10,0,19,1]),([w59,w30,w0,w2],[11,4,9,14,0,18,10,6,16]),([w0,w2,w80,w33],[16,18,13,0,9,23,8,10,11]),([w41,w0,w3,w21],[5,13,4,21,0,10,16,17,1]),([w1,w81,w3,w21],[5,12,10,16,0,13,19,17,1])]
noncomputable def s9_G3x50:=[([w61,w0,w2,w3],[5,15,8,2,1,3,13]),([w25,w0,w71,w2],[15,2,14,0,20,1,19,11,18]),([w1,w365,w2,w3],[8,6,20,12,1,3,24]),([w39,w43,w1,w0],[1,3,4,2,15,5,6]),([w39,w1,w66,w2],[11,20,2,4,9]),([w17,w0,w2,w79],[6,8,11,3,13]),([w17,w56,w0,w3],[12,8,1,3,13]),([w1,w343,w2,w3],[15,5,2,8,9,3,12]),([w0,w77,w3,w11],[13,4,8,6,11]),([w10,w1,w0,w75],[11,5,6,8,10]),([w45,w19,w2,w3],[15,5,9,18,17]),([w1,w65,w82,w3],[5,7,9,16,12]),([w287,w0,w2,w3],[15,8,5,2,11,3,13]),([w159,w1,w2,w3],[15,5,2,8,1,12,9,0])]
noncomputable def s9_G3x51:=[([w43,w17,w0,w3],[8,15,3,1,13]),([w51,w0,w2,w3],[6,8,5,2,11,3,13]),([w17,w0,w77,w3],[6,8,11,3,13]),([w1,w19,w2,w76],[5,7,9,3,12]),([w1,w65,w2,w3],[5,6,8,2,9,3,13]),([w1,w19,w82,w3],[5,7,9,3,12]),([w61,w0,w2,w76],[5,7,2,8,1,3,12]),([w323,w0,w2,w3],[5,6,8,2,1,3,13]),([w48,w60,w2,w3],[5,7,6,24,2,3,14])]
noncomputable def s9_D3:=(BN (BN (BN (BN (BL s9_G3x0) (BN (BL s9_G3x1) (BL s9_G3x2))) (BN (BN (BN (BL s9_G3x3) (BL s9_G3x4)) (BL s9_G3x5)) (BN (BL s9_G3x6) (BN (BL s9_G3x7) (BL s9_G3x8))))) (BN (BN (BN (BN (BL s9_G3x9) (BL s9_G3x10)) (BL s9_G3x11)) (BN (BN (BL s9_G3x12) (BL s9_G3x13)) (BN (BL s9_G3x14) (BL s9_G3x15)))) (BN (BN (BN (BL s9_G3x16) (BL s9_G3x17)) (BN (BL s9_G3x18) (BL s9_G3x19))) (BN (BN (BL s9_G3x20) (BL s9_G3x21)) (BN (BL s9_G3x22) (BL s9_G3x23)))))) (BN (BN (BN (BN (BN (BL s9_G3x24) (BL s9_G3x25)) (BL s9_G3x26)) (BN (BN (BL s9_G3x27) (BL s9_G3x28)) (BN (BL s9_G3x29) (BL s9_G3x30)))) (BN (BN (BN (BL s9_G3x31) (BL s9_G3x32)) (BN (BL s9_G3x33) (BL s9_G3x34))) (BN (BN (BL s9_G3x35) (BL s9_G3x36)) (BN (BL s9_G3x37) (BL s9_G3x38))))) (BN (BN (BN (BL s9_G3x39) (BN (BL s9_G3x40) (BL s9_G3x41))) (BN (BL s9_G3x42) (BL s9_G3x43))) (BN (BN (BN (BL s9_G3x44) (BL s9_G3x45)) (BN (BL s9_G3x46) (BL s9_G3x47))) (BN (BN (BL s9_G3x48) (BL s9_G3x49)) (BN (BL s9_G3x50) (BL s9_G3x51)))))))
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x1 : K true s9_T s9_t 2 s9_D2 s9_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x2 : K true s9_T s9_t 2 s9_D2 s9_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x3 : K true s9_T s9_t 2 s9_D2 s9_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x4 : K true s9_T s9_t 2 s9_D2 s9_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x5 : K true s9_T s9_t 2 s9_D2 s9_G3x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x6 : K true s9_T s9_t 2 s9_D2 s9_G3x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x7 : K true s9_T s9_t 2 s9_D2 s9_G3x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x8 : K true s9_T s9_t 2 s9_D2 s9_G3x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x9 : K true s9_T s9_t 2 s9_D2 s9_G3x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x10 : K true s9_T s9_t 2 s9_D2 s9_G3x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x11 : K true s9_T s9_t 2 s9_D2 s9_G3x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x12 : K true s9_T s9_t 2 s9_D2 s9_G3x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x13 : K true s9_T s9_t 2 s9_D2 s9_G3x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x14 : K true s9_T s9_t 2 s9_D2 s9_G3x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x15 : K true s9_T s9_t 2 s9_D2 s9_G3x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x16 : K true s9_T s9_t 2 s9_D2 s9_G3x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x17 : K true s9_T s9_t 2 s9_D2 s9_G3x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x18 : K true s9_T s9_t 2 s9_D2 s9_G3x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x19 : K true s9_T s9_t 2 s9_D2 s9_G3x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x20 : K true s9_T s9_t 2 s9_D2 s9_G3x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x21 : K true s9_T s9_t 2 s9_D2 s9_G3x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x22 : K true s9_T s9_t 2 s9_D2 s9_G3x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x23 : K true s9_T s9_t 2 s9_D2 s9_G3x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x24 : K true s9_T s9_t 2 s9_D2 s9_G3x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x25 : K true s9_T s9_t 2 s9_D2 s9_G3x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x26 : K true s9_T s9_t 2 s9_D2 s9_G3x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x27 : K true s9_T s9_t 2 s9_D2 s9_G3x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x28 : K true s9_T s9_t 2 s9_D2 s9_G3x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x29 : K true s9_T s9_t 2 s9_D2 s9_G3x29 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x30 : K true s9_T s9_t 2 s9_D2 s9_G3x30 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x31 : K true s9_T s9_t 2 s9_D2 s9_G3x31 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x32 : K true s9_T s9_t 2 s9_D2 s9_G3x32 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x33 : K true s9_T s9_t 2 s9_D2 s9_G3x33 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x34 : K true s9_T s9_t 2 s9_D2 s9_G3x34 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x35 : K true s9_T s9_t 2 s9_D2 s9_G3x35 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x36 : K true s9_T s9_t 2 s9_D2 s9_G3x36 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x37 : K true s9_T s9_t 2 s9_D2 s9_G3x37 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x38 : K true s9_T s9_t 2 s9_D2 s9_G3x38 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x39 : K true s9_T s9_t 2 s9_D2 s9_G3x39 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x40 : K true s9_T s9_t 2 s9_D2 s9_G3x40 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x41 : K true s9_T s9_t 2 s9_D2 s9_G3x41 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x42 : K true s9_T s9_t 2 s9_D2 s9_G3x42 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x43 : K true s9_T s9_t 2 s9_D2 s9_G3x43 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x44 : K true s9_T s9_t 2 s9_D2 s9_G3x44 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x45 : K true s9_T s9_t 2 s9_D2 s9_G3x45 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x46 : K true s9_T s9_t 2 s9_D2 s9_G3x46 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x47 : K true s9_T s9_t 2 s9_D2 s9_G3x47 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x48 : K true s9_T s9_t 2 s9_D2 s9_G3x48 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x49 : K true s9_T s9_t 2 s9_D2 s9_G3x49 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x50 : K true s9_T s9_t 2 s9_D2 s9_G3x50 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x51 : K true s9_T s9_t 2 s9_D2 s9_G3x51 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x0) (LN (LL s9_B s9_W s9_I2 s9_C3x1) (LL s9_B s9_W s9_I2 s9_C3x2))) (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x3) (LL s9_B s9_W s9_I2 s9_C3x4)) (LL s9_B s9_W s9_I2 s9_C3x5)) (LN (LL s9_B s9_W s9_I2 s9_C3x6) (LN (LL s9_B s9_W s9_I2 s9_C3x7) (LL s9_B s9_W s9_I2 s9_C3x8))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x9) (LL s9_B s9_W s9_I2 s9_C3x10)) (LL s9_B s9_W s9_I2 s9_C3x11)) (LN (LN (LL s9_B s9_W s9_I2 s9_C3x12) (LL s9_B s9_W s9_I2 s9_C3x13)) (LN (LL s9_B s9_W s9_I2 s9_C3x14) (LL s9_B s9_W s9_I2 s9_C3x15)))) (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x16) (LL s9_B s9_W s9_I2 s9_C3x17)) (LN (LL s9_B s9_W s9_I2 s9_C3x18) (LL s9_B s9_W s9_I2 s9_C3x19))) (LN (LN (LL s9_B s9_W s9_I2 s9_C3x20) (LL s9_B s9_W s9_I2 s9_C3x21)) (LN (LL s9_B s9_W s9_I2 s9_C3x22) (LL s9_B s9_W s9_I2 s9_C3x23)))))) (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x24) (LL s9_B s9_W s9_I2 s9_C3x25)) (LL s9_B s9_W s9_I2 s9_C3x26)) (LN (LN (LL s9_B s9_W s9_I2 s9_C3x27) (LL s9_B s9_W s9_I2 s9_C3x28)) (LN (LL s9_B s9_W s9_I2 s9_C3x29) (LL s9_B s9_W s9_I2 s9_C3x30)))) (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x31) (LL s9_B s9_W s9_I2 s9_C3x32)) (LN (LL s9_B s9_W s9_I2 s9_C3x33) (LL s9_B s9_W s9_I2 s9_C3x34))) (LN (LN (LL s9_B s9_W s9_I2 s9_C3x35) (LL s9_B s9_W s9_I2 s9_C3x36)) (LN (LL s9_B s9_W s9_I2 s9_C3x37) (LL s9_B s9_W s9_I2 s9_C3x38))))) (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x39) (LN (LL s9_B s9_W s9_I2 s9_C3x40) (LL s9_B s9_W s9_I2 s9_C3x41))) (LN (LL s9_B s9_W s9_I2 s9_C3x42) (LL s9_B s9_W s9_I2 s9_C3x43))) (LN (LN (LN (LL s9_B s9_W s9_I2 s9_C3x44) (LL s9_B s9_W s9_I2 s9_C3x45)) (LN (LL s9_B s9_W s9_I2 s9_C3x46) (LL s9_B s9_W s9_I2 s9_C3x47))) (LN (LN (LL s9_B s9_W s9_I2 s9_C3x48) (LL s9_B s9_W s9_I2 s9_C3x49)) (LN (LL s9_B s9_W s9_I2 s9_C3x50) (LL s9_B s9_W s9_I2 s9_C3x51)))))))
noncomputable def s9_G4x0:=[([w10,w29,w1,w0,w3],[6,8,2,13,0,4,1,19,16,5]),([w10,w13,w1,w0,w3],[6,8,5,0,1,4,16,13,2]),([w10,w18,w1,w0,w2],[6,8,5,0,2,3,16,11,1])]
noncomputable def s9_G4x1:=[([w13,w28,w0,w2,w3],[3,1,5,20,0,7,4,15,2,6]),([w29,w0,w31,w2,w3],[1,15,0,19,3,7,20,2,18,8,24]),([w13,w16,w0,w2,w3],[3,1,6,0,4,7,13,20,5]),([w13,w1,w0,w2,w3],[8,6,3,1,7,2,4,5,0]),([w224,w1,w0,w2,w3],[6,8,4,2,0,3,1,5]),([w29,w1,w0,w2,w3],[6,1,8,3,0,5,2,13,4,7]),([w1,w340,w0,w2,w3],[7,5,6,8,1,3,4]),([w317,w1,w0,w2,w3],[8,6,4,2,3,1,7])]
noncomputable def s9_G4x2:=[([w1,w0,w2,w86],[8,6,7,4,2,3,1,0]),([w52,w29,w1,w0,w2],[6,8,3,1,0,18,13,4,7]),([w29,w18,w0,w2,w3],[8,6,5,19,0,7,3,2,13,11]),([w217,w1,w0,w2,w3],[6,5,7,0,2,4,1,14,3]),([w60,w1,w0,w2,w3],[8,6,4,2,3,0,5,1])]
noncomputable def s9_G4x3:=[([w1,w0,w2,w393,w3],[5,7,6,8,1,3,2]),([w1,w0,w2,w11,w21],[8,6,1,10,0,7,3,18,16,4]),([w1,w0,w180,w2,w3],[8,7,1,0,6,4,5,19,2,3,16]),([w250,w1,w0,w2,w3],[5,7,8,6,3,1,2]),([w10,w15,w1,w0,w2],[7,5,8,0,2,3,16,9,1]),([w1,w0,w2,w3,w21],[5,6,7,8,0,2,10,3,4,1]),([w10,w9,w1,w0,w2],[7,5,6,8,4,2,0])]
noncomputable def s9_G4x4:=[([w260,w1,w0,w2,w3],[1,3,5,7,0,6,2,4,17]),([w111,w1,w0,w2,w3],[3,1,5,4,0,7,6,2,20,17]),([w165,w1,w0,w2,w3],[8,4,1,0,3,7,5,6,2,15,13]),([w1,w2,w20,w3,w33],[7,5,8,14,0,4,6,12,9,1]),([w56,w1,w0,w2,w3],[8,6,4,3,1,0,5,2]),([w24,w15,w1,w2,w3],[5,7,8,17,0,6,3,2,12,9]),([w1,w0,w178,w2,w3],[5,6,1,0,7,4,8,17,2,3,16]),([w1,w0,w352,w2,w3],[5,7,2,4,1,3,6])]
noncomputable def s9_G4x5:=[([w1,w31,w2,w20,w3],[1,3,8,20,0,6,4,7,15,2]),([w16,w1,w2,w20,w3],[1,3,4,0,7,20,8,6,12]),([w12,w1,w2,w20,w3],[7,5,4,0,1,8,14,12,6]),([w1,w0,w2,w20,w3],[5,7,1,3,8,4,6,2,0]),([w24,w62,w0,w2,w3],[1,3,5,7,0,13,6,4,12]),([w10,w24,w1,w0,w3],[7,5,2,12,0,4,1,17,16,8]),([w1,w0,w2,w387,w3],[5,7,6,8,3,1,2]),([w48,w1,w0,w2,w3],[5,7,4,2,3,0,6,1])]
noncomputable def s9_G4x6:=[([w24,w28,w1,w2,w3],[1,15,0,17,6,3,20,2,14,5,24]),([w24,w1,w0,w2,w3],[5,1,7,3,0,8,2,6,4,12]),([w10,w1,w0,w20,w3],[7,5,8,0,1,4,16,12,2]),([w228,w1,w0,w2,w3],[7,5,6,8,2,4,3]),([w26,w24,w1,w2,w3],[5,1,0,12,17,15,4,9,20,2,14,11]),([w220,w1,w0,w2,w3],[5,6,2,4,0,1,3,8,15]),([w24,w1,w30,w2,w3],[5,9,0,17,7,20,2,14,15,12,3,21])]
noncomputable def s9_G4x7:=[([w1,w0,w70,w2,w3],[5,7,4,1,3,0,6,2]),([w1,w70,w2,w3],[8,6,7,20,4,3,1,0]),([w29,w0,w2,w32,w3],[6,3,0,5,13,19,2,15,9,4,11]),([w1,w0,w171,w2,w3],[5,1,4,0,3,6,15,7,8,12,2]),([w1,w0,w2,w84],[7,5,6,4,10,3,1,0])]
noncomputable def s9_G4x8:=[([w14,w24,w1,w2,w3],[3,1,8,17,0,6,5,15,12,2]),([w49,w29,w1,w2,w3],[1,3,6,8,0,12,13,4,7]),([w1,w0,w2,w3,w86],[8,6,4,2,7,0,5,1]),([w1,w0,w2,w3,w423],[5,7,6,8,2,4,3]),([w13,w0,w2,w3,w11],[8,6,1,0,4,13,7,5,18]),([w17,w1,w0,w7,w3],[6,8,2,10,0,4,7,19,16,3]),([w27,w1,w0,w2,w21],[6,10,0,18,3,8,7,22,11,9,4]),([w1,w19,w2,w20,w3],[5,7,1,3,4,2,0]),([w44,w1,w0,w3],[5,7,4,2,17,6,3,0])]
noncomputable def s9_G4x9:=[([w1,w0,w2,w78,w3],[5,7,8,1,3,0,6,2]),([w53,w1,w0,w2,w3],[7,6,8,1,3,0,5,2]),([w29,w1,w0,w3,w21],[8,16,0,13,2,6,5,22,19,17,1]),([w13,w1,w0,w3,w21],[8,6,4,16,0,2,5,13,10,1]),([w25,w10,w1,w0,w2],[6,8,1,11,0,3,2,5,18,16]),([w56,w0,w2,w3],[20,6,7,5,4,3,1,0]),([w1,w0,w74,w3],[7,5,6,4,2,3,10,0])]
noncomputable def s9_G4x10:=[([w1,w19,w0,w7,w3],[7,5,2,10,0,4,6,17,16,3]),([w1,w30,w0,w2,w21],[7,14,0,10,3,5,11,6,21,9,4]),([w12,w1,w0,w2,w21],[7,5,1,10,0,3,6,14,16,4]),([w1,w0,w7,w2,w21],[5,6,0,10,16,15,18,11,14,9,2,4]),([w51,w0,w2,w3,w21],[6,8,5,7,0,2,10,3,11]),([w1,w65,w2,w3,w21],[5,7,6,8,0,2,10,3,9]),([w48,w1,w2,w3],[5,7,8,6,17,2,3,0])]
noncomputable def s9_G4x11:=[([w27,w29,w0,w2,w3],[6,19,0,11,8,15,13,3,20,2,18,22]),([w1,w0,w7,w32,w3],[6,19,0,1,8,13,7,22,12,17,3,16]),([w25,w1,w0,w75,w3],[6,8,4,2,0,19,3,7,11]),([w1,w0,w73,w3],[8,6,7,4,2,3,10,0]),([w1,w0,w2,w77,w3],[5,6,8,1,3,0,7,2]),([w1,w0,w74,w3,w33],[5,7,2,4,0,6,9,3,10])]
noncomputable def s9_G4x12:=[([w1,w167,w0,w2,w3],[7,3,6,0,1,4,5,19,8,2,17]),([w1,w0,w75,w3],[8,6,7,19,4,2,3,0]),([w24,w1,w0,w3,w21],[5,12,0,16,2,7,8,19,21,17,1]),([w10,w1,w0,w2,w33],[7,5,1,9,0,3,2,14,16,8])]
noncomputable def s9_G4x13:=[([w1,w0,w69,w2,w3],[5,7,6,1,3,0,8,2]),([w286,w1,w0,w2,w3],[7,5,6,8,1,3,4]),([w25,w1,w0,w73,w3],[6,8,4,2,0,10,3,7,11]),([w57,w1,w0,w2,w3],[7,5,6,8,1,0,2,3]),([w9,w1,w19,w0,w3],[5,7,6,0,3,2,10,17,4]),([w26,w9,w1,w0,w3],[5,7,4,17,0,2,3,6,12,10]),([w46,w1,w0,w2,w3],[7,5,6,8,1,0,2,3]),([w1,w0,w2,w184,w3],[5,8,3,0,7,2,12,6,4,10,1]),([w10,w1,w0,w2,w3],[7,5,6,8,4,3,1,2,0])]
noncomputable def s9_G4x14:=[([w43,w1,w0,w2,w3],[5,8,6,3,1,0,7,2]),([w25,w13,w0,w2,w3],[8,6,5,18,0,7,4,1,13,11]),([w9,w17,w1,w0,w3],[8,6,7,0,3,2,10,19,4]),([w1,w0,w2,w188,w3],[5,6,3,0,8,2,13,7,4,10,1]),([w1,w0,w2,w3,w434],[5,7,6,0,2,4,9,3,1]),([w1,w0,w2,w3,w84],[5,7,6,2,4,0,8,1]),([w24,w1,w0,w67,w2],[5,7,1,3,0,14,6,4,12]),([w44,w1,w0,w3,w33],[5,7,4,2,0,6,9,3,17]),([w60,w0,w2,w3],[8,6,7,5,19,2,3,0])]
noncomputable def s9_G4x15:=[([w14,w29,w0,w2,w3],[3,1,5,19,0,7,8,15,13,2]),([w9,w1,w0,w32,w3],[8,6,4,19,0,2,3,13,1,7]),([w13,w17,w0,w2,w3],[8,6,3,1,2,4,0]),([w1,w0,w20,w3,w21],[5,7,4,16,0,8,2,12,10,1]),([w26,w1,w0,w7,w3],[7,10,0,17,4,5,6,13,12,21,3]),([w1,w0,w2,w82,w3],[5,7,8,1,3,0,6,2])]
noncomputable def s9_G4x16:=[([w305,w1,w0,w2,w3],[1,3,8,6,0,19,5,4,2]),([w239,w1,w0,w2,w3],[1,3,5,7,0,2,4,6]),([w53,w1,w0,w3],[7,4,2,6,8,1,3,0]),([w1,w0,w2,w183,w3],[5,1,8,0,3,2,13,7,12,6,4]),([w49,w1,w0,w2,w3],[7,2,4,1,3,0,5,6]),([w40,w1,w0,w2],[11,5,3,1,6,8,2,0]),([w266,w1,w0,w2,w3],[8,6,4,2,3,1,7]),([w58,w1,w0,w2,w3],[8,4,2,3,1,0,5,6])]
noncomputable def s9_G4x17:=[([w17,w29,w1,w0,w3],[6,1,8,3,0,2,13]),([w1,w0,w2,w3,w198],[5,6,2,0,7,3,14,8,16,4,1]),([w24,w1,w2,w20,w3],[5,1,7,3,0,20,14,12]),([w1,w0,w2,w3,w83],[5,7,6,8,2,0,4,1]),([w26,w24,w1,w0,w3],[3,0,1,4,2,24,19,6,13,8,17,12]),([w26,w1,w2,w3,w33],[5,14,0,12,7,15,4,9,20,21,17,1])]
noncomputable def s9_G4x18:=[([w28,w1,w0,w78,w3],[1,3,2,4,0,19,20,8,7]),([w1,w0,w78,w3],[8,7,19,4,2,3,1,0]),([w29,w1,w70,w2,w3],[1,3,8,6,0,20,13,4,7]),([w40,w1,w0,w2,w32],[6,8,1,3,0,5,13,2,11]),([w26,w1,w0,w2,w83],[5,7,1,3,0,9,2,8,12]),([w48,w1,w2,w3,w21],[5,7,6,8,0,2,10,3,17]),([w10,w1,w0,w2,w21],[7,6,5,8,0,10,11,9])]
noncomputable def s9_G4x19:=[([w49,w1,w2,w3],[7,8,6,12,4,1,3,0]),([w1,w342,w0,w2,w3],[7,5,2,4,1,3,8]),([w26,w1,w0,w20,w3],[5,1,7,3,0,4,12]),([w58,w0,w2,w3],[8,7,5,19,2,3,1,0])]
noncomputable def s9_G4x20:=[([w1,w19,w20,w3],[7,5,3,1,0,4,2,12])]
noncomputable def s9_G4x21:=[([w14,w28,w0,w2,w3],[4,3,2,1,0,20,19,18]),([w14,w1,w0,w2,w3],[4,2,3,1,7,6,8,5,0]),([w16,w28,w1,w2,w3],[2,1,4,3,0,6,20]),([w16,w1,w0,w2,w3],[2,4,1,3,5,8,7,6,0]),([w307,w1,w0,w2,w3],[2,4,5,7,0,14,6,1,3]),([w28,w1,w0,w2,w85],[2,4,3,1,0,6,20,8,7]),([w1,w0,w2,w85],[8,6,7,4,2,3,1,0]),([w223,w1,w0,w2,w3],[2,4,8,6,0,3,1,5]),([w28,w1,w31,w2,w3],[2,1,0,4,6,3,5,7,17,14]),([w28,w0,w31,w2,w3],[2,1,0,4,3,7,6,19,18,8]),([w14,w1,w31,w2,w3],[4,3,2,1,0,15,17,14]),([w16,w0,w31,w2,w3],[2,1,4,3,0,7,15]),([w28,w1,w0,w2,w3],[2,1,4,3,0,5,6,15,8,7]),([w1,w0,w31,w2,w3],[2,1,4,3,0,15,5,6,7,8]),([w14,w16,w1,w2,w3],[4,2,3,1,7,5,0]),([w14,w16,w0,w2,w3],[4,2,3,1,6,8,0]),([w14,w16,w2,w3],[4,2,3,1,0,6,5,15]),([w313,w1,w0,w2,w3],[6,5,7,0,4,3,1,2,17]),([w13,w17,w0,w3],[8,6,3,1,0,2,4,13]),([w285,w1,w0,w2,w3],[6,8,5,0,2,4,3,1,11]),([w278,w1,w0,w2,w3],[7,5,2,4,1,3,8]),([w18,w1,w0,w2,w11],[8,6,4,2,7,5,0]),([w25,w1,w0,w2,w11],[8,4,6,2,0,1,11]),([w25,w1,w66,w2,w3],[2,4,8,6,0,20,3,7,11]),([w1,w64,w0,w2,w3],[7,4,2,3,1,0,5,6]),([w1,w64,w2,w3],[8,6,7,4,2,3,9,0]),([w27,w57,w1,w0,w3],[6,8,2,4,0,13,5,1,11]),([w1,w338,w0,w2,w3],[5,6,8,0,2,4,1,11,3]),([w268,w1,w0,w2,w3],[5,7,6,0,4,3,1,2,12]),([w30,w0,w72,w2,w3],[2,4,7,5,0,15,9,1,8]),([w45,w1,w0,w2,w3],[8,4,2,3,1,0,5,6]),([w45,w0,w2,w3],[8,7,5,4,2,18,1,0]),([w12,w1,w30,w2,w3],[7,2,5,4,0,9,15,12]),([w1,w30,w0,w82,w3],[5,7,2,4,0,16,9,1,8]),([w1,w30,w0,w2,w33],[4,0,2,3,1,23,18,14,9,11,6,8]),([w12,w1,w0,w2,w33],[7,2,5,4,0,9,11,10]),([w318,w1,w0,w2,w3],[8,6,4,2,3,1,7]),([w41,w1,w0,w2,w3],[8,6,4,3,1,0,5,2]),([w41,w0,w7,w2,w3],[6,8,5,7,0,4,18,10,1]),([w41,w0,w2,w3],[8,6,7,5,4,18,1,0]),([w42,w1,w0,w2,w3],[7,5,2,4,1,0,6,3]),([w42,w1,w7,w2,w3],[5,7,6,8,0,4,12,10,1]),([w42,w1,w2,w3],[7,5,8,6,12,4,1,0]),([w1,w0,w7,w2,w3],[5,6,7,8,0,4,2,3,10,1])]
noncomputable def s9_G4x22:=[([w12,w28,w1,w2,w3],[2,4,6,15,0,8,1,20,14,5]),([w1,w30,w31,w2,w3],[2,20,0,1,6,4,7,23,3,17,14]),([w12,w14,w1,w2,w3],[2,4,5,0,1,8,14,15,6]),([w277,w1,w0,w2,w3],[2,4,5,0,6,8,3,1,11]),([w107,w1,w0,w2,w3],[2,4,6,1,0,5,8,3,15,11]),([w16,w1,w30,w2,w3],[2,4,6,9,0,8,7,20,14,3]),([w26,w29,w1,w0,w3],[1,13,0,17,2,3,19,6,16,5,24]),([w25,w18,w0,w2,w3],[8,4,6,2,0,5,11]),([w18,w0,w2,w11],[8,6,4,2,0,1,3,11]),([w1,w169,w0,w2,w3],[7,4,1,0,2,8,5,20,6,3,14]),([w27,w1,w68,w2,w3],[2,4,6,8,0,14,5,1,11]),([w55,w1,w0,w2,w3],[7,5,2,4,1,0,6,3]),([w55,w1,w2,w3],[15,5,8,6,2,4,1,0]),([w245,w1,w0,w2,w3],[5,7,2,4,0,9,6,1,3]),([w1,w0,w2,w76],[8,7,5,16,2,3,1,0]),([w1,w0,w72,w2,w3],[8,6,4,2,1,0,5,3]),([w0,w72,w2,w3],[7,5,8,15,2,4,1,0]),([w45,w30,w0,w2,w3],[2,4,5,7,0,18,9,1,8]),([w12,w1,w0,w2,w3],[7,5,2,4,8,3,1,6,0]),([w1,w0,w82,w3],[8,7,5,4,2,16,1,0]),([w1,w0,w7,w2,w33],[5,9,0,16,7,18,11,14,21,8,2,10]),([w1,w166,w0,w2,w3],[6,2,1,0,4,5,7,20,18,8,3]),([w1,w30,w0,w2,w3],[5,2,7,4,0,6,3,9,1,8]),([w1,w339,w0,w2,w3],[7,5,2,4,1,3,8])]
noncomputable def s9_G4x23:=[([w25,w0,w31,w2,w3],[2,15,0,18,4,7,20,19,1,8,23]),([w115,w1,w0,w2,w3],[4,2,5,3,0,7,6,1,20,14]),([w219,w1,w0,w2,w3],[2,4,5,7,0,6,1,14,3]),([w25,w14,w0,w2,w3],[4,2,5,18,0,7,8,1,15,11]),([w47,w1,w2,w32,w3],[1,3,6,8,0,5,13,2,17]),([w113,w1,w0,w2,w3],[8,6,4,3,0,7,2,1,19,18]),([w25,w1,w0,w2,w3],[6,2,8,4,0,5,1,3,7,11]),([w1,w0,w177,w2,w3],[5,2,3,0,4,6,15,7,8,9,1]),([w18,w1,w0,w2,w3],[8,6,4,2,7,1,3,5,0]),([w1,w0,w66,w2,w3],[5,7,2,4,3,0,6,1]),([w1,w66,w2,w3],[8,6,7,20,4,2,3,0]),([w25,w1,w64,w2,w3],[2,4,8,6,0,9,3,7,11]),([w1,w19,w0,w20,w3],[7,5,1,3,8,6,0]),([w59,w1,w0,w2,w3],[8,6,4,2,3,0,5,1]),([w158,w1,w0,w2,w3],[8,2,3,0,4,7,5,6,1,15,11]),([w162,w1,w0,w2,w3],[6,4,3,0,8,7,5,2,1,13,11])]
noncomputable def s9_G4x24:=[([w28,w18,w0,w2,w3],[2,4,5,20,0,7,3,6,15,1]),([w43,w1,w0,w3],[5,4,2,17,6,3,1,0]),([w1,w0,w71,w2,w3],[5,6,8,2,4,0,7,1]),([w39,w1,w0,w2,w3],[7,5,6,2,4,0,8,1]),([w16,w18,w0,w2,w3],[2,4,3,0,6,20,5,7,11]),([w29,w1,w0,w2,w86],[6,8,3,1,0,2,13,4,7]),([w27,w1,w0,w77,w3],[6,8,2,4,0,16,5,1,11]),([w26,w1,w19,w2,w3],[5,1,7,3,0,15,9,12]),([w26,w61,w0,w2,w3],[1,3,5,7,0,15,2,8,12]),([w24,w1,w0,w2,w84],[5,7,3,1,0,10,6,4,12]),([w59,w0,w2,w3],[20,6,7,5,4,2,3,0])]
noncomputable def s9_G4x25:=[([w256,w1,w0,w2,w3],[1,3,5,0,6,2,4,8,15]),([w257,w1,w0,w2,w3],[2,4,5,0,6,1,3,7,15]),([w1,w335,w0,w2,w3],[5,7,8,6,4,2,1]),([w25,w0,w2,w32,w3],[8,13,0,18,5,6,1,15,4,22,11]),([w1,w0,w32,w20,w3],[1,3,4,19,0,2,8,7,13,12]),([w47,w1,w0,w2,w3],[5,4,2,3,1,0,7,6]),([w1,w0,w2,w3,w433],[6,8,5,0,2,1,3,13,4]),([w1,w0,w358,w2,w3],[7,5,2,4,1,3,6]),([w15,w1,w0,w2,w11],[4,2,7,0,8,1,9,18,3]),([w273,w1,w0,w2,w3],[5,7,4,2,3,1,6]),([w25,w27,w0,w2,w3],[6,2,0,4,5,1,15,13,3,11,18]),([w1,w0,w68,w2,w3],[5,2,4,1,3,0,7,6]),([w1,w68,w2,w3],[8,6,5,4,2,14,1,0]),([w27,w55,w1,w2,w3],[2,4,6,8,0,15,5,1,11]),([w27,w1,w0,w2,w33],[2,9,0,18,3,4,7,23,11,8,10]),([w288,w1,w0,w2,w3],[6,8,2,4,1,3,5]),([w50,w1,w0,w2,w3],[6,2,4,1,3,0,5,8])]
noncomputable def s9_G4x26:=[([w27,w28,w0,w2,w3],[2,20,0,1,7,4,3,6,19,18,23]),([w1,w0,w173,w2,w3],[5,2,8,0,4,1,7,11,6,9,3]),([w1,w0,w2,w79,w32],[6,8,1,3,0,5,13,2,16]),([w1,w0,w2,w79],[8,6,5,16,2,3,1,0]),([w236,w1,w0,w2,w3],[6,5,2,4,0,1,3,7,20]),([w1,w329,w0,w2,w3],[5,7,8,6,4,2,1]),([w27,w1,w0,w2,w3],[6,2,4,8,0,7,3,5,1,11]),([w9,w1,w0,w2,w11],[8,6,7,0,4,1,10,18,3]),([w1,w0,w2,w75,w3],[5,7,6,8,3,0,2,1]),([w12,w15,w1,w2,w3],[7,5,2,4,3,1,0]),([w60,w0,w2,w3,w21],[6,8,5,7,0,2,10,3,19]),([w10,w9,w1,w0],[7,5,6,8,0,3,1,10])]
noncomputable def s9_G4x27:=[([w15,w1,w31,w2,w3],[2,4,8,20,0,6,3,15,1,7]),([w1,w0,w69,w3],[7,5,6,4,2,3,1,0]),([w15,w16,w1,w2,w3],[4,2,7,0,3,6,9,20,8]),([w47,w1,w2,w3],[5,8,6,17,2,3,1,0]),([w1,w0,w2,w3,w195],[8,2,7,0,6,3,18,5,16,4,1]),([w17,w1,w0,w20,w3],[1,3,8,0,7,19,4,2,12]),([w57,w1,w0,w3],[13,5,4,2,6,8,1,0]),([w112,w1,w0,w2,w3],[5,7,4,3,0,6,2,1,17,14]),([w1,w62,w0,w2,w3],[6,4,2,3,1,0,5,8]),([w62,w0,w2,w3],[7,5,6,4,13,3,1,0]),([w46,w1,w0,w3],[7,5,4,2,12,8,1,0]),([w15,w1,w0,w2,w3],[5,7,4,2,6,1,8,3,0]),([w50,w0,w2,w3],[6,7,5,2,4,11,3,0]),([w1,w336,w0,w2,w3],[6,8,4,2,3,1,5]),([w1,w0,w172,w2,w3],[5,4,3,0,7,6,8,12,9,2,1])]
noncomputable def s9_G4x28:=[([w54,w1,w0,w2,w3],[5,7,8,4,2,0,6,1]),([w28,w0,w2,w32,w3],[1,2,0,20,7,3,6,19,18,24,4]),([w16,w0,w2,w32,w3],[1,3,7,13,0,5,6,20,19,4]),([w16,w27,w0,w2,w3],[2,4,7,11,0,5,6,20,18,3]),([w52,w1,w0,w2,w3],[5,7,8,6,4,0,2,1]),([w1,w0,w2,w32,w3],[6,1,8,3,0,5,13,2,7,4]),([w1,w0,w77,w3],[8,6,5,4,2,16,1,0]),([w276,w1,w0,w2,w3],[5,7,8,6,4,2,1]),([w1,w0,w67,w2,w3],[5,7,6,8,4,0,2,1]),([w9,w1,w0,w2,w3],[5,7,8,6,2,1,4,3,0]),([w1,w330,w0,w2,w3],[8,6,4,2,3,1,5])]
noncomputable def s9_G4x29:=[([w116,w1,w0,w2,w3],[1,3,6,2,0,5,8,4,15,13]),([w235,w1,w0,w2,w3],[1,3,5,0,6,8,4,13,2]),([w161,w1,w0,w2,w3],[7,2,1,0,3,8,5,6,4,20,17]),([w24,w17,w1,w0,w3],[1,3,2,12,0,4,7,8,19,17]),([w1,w19,w0,w2,w3],[7,5,1,3,8,4,2,6,0]),([w1,w0,w2,w83],[8,9,7,5,2,3,1,0]),([w1,w94,w0,w2,w3],[5,2,1,0,7,8,6,4,3,17,14])]
noncomputable def s9_G4x30:=[([w24,w1,w0,w32,w3],[1,19,0,12,2,3,8,24,7,17,16]),([w1,w19,w30,w2,w3],[5,7,6,9,0,8,2,17,14,3]),([w12,w26,w1,w2,w3],[7,5,6,12,0,8,1,17,14,4]),([w51,w1,w0,w2,w3],[6,8,2,1,3,0,5,4]),([w1,w65,w0,w2,w3],[7,5,2,1,3,0,6,4])]
noncomputable def s9_G4x31:=[([w53,w28,w1,w0,w3],[1,3,4,2,0,6,20,8,7]),([w1,w63,w2,w3],[8,6,15,5,2,3,1,0]),([w17,w27,w0,w2,w3],[6,8,7,11,0,5,2,19,18,3]),([w1,w0,w174,w2,w3],[6,2,1,0,3,5,20,7,19,8,4]),([w26,w58,w0,w2,w3],[1,3,5,7,0,19,2,8,12])]
noncomputable def s9_G4x32:=[([w17,w0,w31,w2,w3],[1,3,7,15,0,5,2,20,19,8]),([w17,w1,w0,w2,w3],[6,8,1,3,5,4,7,2,0]),([w29,w1,w19,w0,w3],[1,3,2,13,0,4,6,5,19,17]),([w1,w63,w2,w32,w3],[1,3,6,8,0,5,13,2,15]),([w40,w1,w0,w2,w3],[7,5,6,8,2,0,4,1]),([w13,w1,w19,w0,w3],[3,1,6,0,5,13,2,4,17]),([w13,w26,w1,w0,w3],[3,1,4,17,0,2,5,13,12,6]),([w108,w1,w0,w2,w3],[6,8,2,1,0,5,4,3,13,11]),([w17,w18,w0,w2,w3],[6,8,3,0,2,5,19,7,11]),([w1,w0,w73,w2,w3],[8,6,7,3,1,0,5,2])]
noncomputable def s9_G4x33:=[([w54,w28,w1,w0,w2],[2,4,3,1,0,18,20,8,7]),([w1,w0,w2,w3,w430],[2,4,5,0,6,1,3,15,8]),([w1,w0,w2,w185,w3],[5,6,4,0,8,1,7,11,2,10,3]),([w27,w18,w1,w0,w2],[8,4,6,2,0,3,11]),([w24,w1,w19,w0,w3],[7,1,5,3,0,2,12]),([w24,w56,w0,w2,w3],[1,3,5,7,0,20,6,4,12]),([w15,w1,w30,w0,w2],[5,4,7,2,0,9,18,16]),([w59,w0,w2,w3,w33],[2,4,5,7,0,6,9,3,20]),([w12,w15,w1,w2],[7,5,2,4,0,3,1,9]),([w9,w1,w0,w7,w2],[5,8,6,7,0,10,18,14])]
noncomputable def s9_G4x34:=[([w0,w31,w2,w3,w11],[4,2,7,15,0,1,5,8,20,18]),([w1,w0,w2,w411,w3],[1,3,5,0,6,2,4,15,7]),([w1,w0,w356,w2,w3],[5,7,6,8,1,3,4]),([w1,w0,w2,w3,w426],[5,7,6,8,2,4,3]),([w14,w0,w2,w3,w11],[4,2,1,0,8,15,7,5,18]),([w1,w0,w2,w11,w33],[4,2,1,9,0,7,3,18,14,8]),([w1,w0,w2,w3,w11],[8,6,4,2,7,1,5,3,0]),([w9,w1,w30,w0,w2],[5,7,3,14,0,1,4,9,10,6]),([w44,w1,w0,w2,w3],[5,7,8,6,3,0,2,1]),([w15,w1,w0,w7,w2],[5,7,3,16,0,1,8,9,10,2])]
noncomputable def s9_G4x35:=[([w54,w1,w0,w2],[18,7,3,1,8,4,2,0]),([w28,w1,w2,w3,w33],[2,14,0,15,6,4,5,23,20,17,1]),([w1,w0,w69,w31,w3],[1,3,2,4,0,15,5,6,7]),([w14,w1,w2,w3,w33],[4,2,8,14,0,6,5,15,9,1]),([w1,w0,w2,w3,w194],[6,4,7,0,2,3,18,5,14,8,1]),([w52,w1,w0,w2],[18,7,3,1,8,6,4,0]),([w17,w0,w2,w32,w3],[6,1,8,3,0,13,15,11]),([w1,w0,w2,w76,w3],[5,7,2,4,8,0,6,1]),([w1,w0,w67,w2],[14,6,7,5,3,1,4,0]),([w1,w0,w2,w3,w33],[5,2,7,4,0,6,9,3,8,1]),([w12,w15,w1,w0,w2],[7,5,2,4,8,6,0]),([w10,w1,w0,w7,w3],[7,6,5,8,0,10,13,12])]
noncomputable def s9_G4x36:=[([w1,w0,w2,w3,w85],[8,6,4,2,7,0,5,1]),([w14,w17,w0,w2,w3],[3,1,2,0,8,15,7,5,19]),([w13,w29,w0,w2,w3],[8,3,6,1,0,13,20,18]),([w18,w0,w2,w3,w11],[8,6,4,2,1,3,0]),([w25,w27,w1,w0,w2],[2,0,4,1,3,11,18,5,9,7,14]),([w15,w1,w19,w2,w3],[5,7,2,0,3,6,9,17,8]),([w46,w1,w30,w0,w3],[5,7,2,4,0,12,9,1,8]),([w1,w30,w2,w3,w33],[5,2,0,9,14,15,13,20,12,3,17,1]),([w12,w9,w1,w0,w2],[7,5,4,0,6,3,14,1,10]),([w9,w1,w0,w3,w21],[5,8,6,7,0,10,19,17]),([w1,w92,w0,w2,w3],[6,2,1,0,8,5,7,19,18,4,3])]
noncomputable def s9_G4x37:=[([w26,w1,w31,w2,w3],[1,20,0,2,6,3,4,7,24,17,14]),([w1,w0,w71,w31,w2],[2,4,1,3,0,15,5,6,14]),([w39,w1,w0,w31,w2],[2,4,1,3,0,15,5,6,7]),([w26,w16,w1,w2,w3],[1,3,6,12,0,8,7,4,20,17]),([w13,w17,w1,w0,w3],[8,6,3,1,7,5,0]),([w18,w1,w30,w0,w2],[4,2,3,14,0,1,5,11,9,6]),([w25,w1,w30,w0,w2],[4,14,0,11,1,2,5,18,23,6,16]),([w25,w12,w1,w0,w2],[2,4,1,11,0,3,6,5,18,14]),([w26,w1,w0,w2,w3],[5,1,7,3,0,6,4,2,8,12]),([w109,w1,w0,w2,w3],[7,5,2,1,0,8,4,3,12,9]),([w50,w0,w2,w3,w33],[2,4,5,7,0,6,9,3,11]),([w1,w0,w2,w80,w3],[8,6,4,2,1,0,5,3]),([w0,w7,w2,w80,w3],[6,8,5,7,0,4,13,10,1]),([w0,w2,w80,w3],[13,4,6,8,7,5,1,0]),([w1,w0,w2,w81,w3],[7,5,4,1,3,0,6,2]),([w1,w7,w2,w81,w3],[5,7,6,8,0,14,4,10,1]),([w1,w2,w81,w3],[4,7,5,8,6,14,1,0])]
noncomputable def s9_G4x38:=[([w1,w0,w71,w2],[14,6,5,3,1,4,2,0]),([w39,w1,w0,w2],[7,5,3,1,6,2,4,0]),([w29,w1,w0,w32,w3],[1,0,3,2,4,13,19,5,12,7,17]),([w13,w1,w0,w32,w3],[8,3,1,6,0,13,17,16]),([w12,w18,w1,w0,w2],[2,4,5,0,6,3,14,11,1]),([w18,w1,w0,w7,w2],[8,6,3,16,0,1,5,11,10,2]),([w25,w1,w0,w7,w2],[8,11,0,16,1,6,5,18,22,14,2]),([w1,w0,w2,w189,w3],[5,4,8,0,7,1,6,9,2,10,3]),([w218,w1,w0,w2,w3],[5,6,8,0,2,1,3,4,13]),([w26,w1,w0,w2,w76],[5,7,1,3,0,16,2,8,12]),([w1,w0,w7,w3,w21],[5,6,0,10,16,15,13,19,12,17,3,1])]
noncomputable def s9_G4x39:=[([w28,w1,w19,w2,w3],[1,3,6,15,0,8,2,5,20,17]),([w43,w1,w0,w31,w3],[1,3,4,2,0,15,5,6,17]),([w14,w1,w19,w2,w3],[3,1,2,0,5,15,6,8,17]),([w0,w2,w32,w3,w11],[8,6,7,13,0,1,5,4,19,18]),([w1,w63,w0,w2,w3],[7,5,2,1,3,0,6,4]),([w27,w0,w2,w3,w11],[6,2,4,8,0,15,13,11]),([w15,w27,w1,w0,w2],[4,2,3,18,0,1,8,11,9,7]),([w1,w61,w0,w2,w3],[8,6,2,3,1,0,5,4]),([w61,w0,w2,w3],[8,15,7,5,2,3,1,0]),([w1,w0,w74,w2,w3],[5,7,6,3,1,0,8,2])]
noncomputable def s9_G4x40:=[([w1,w0,w2,w79,w3],[5,6,8,2,4,0,7,1]),([w9,w27,w1,w0,w2],[8,6,3,18,0,1,4,11,10,7]),([w15,w1,w2,w3,w33],[5,4,2,7,0,9,20,17]),([w51,w0,w2,w3],[6,8,7,5,2,11,3,0]),([w1,w65,w2,w3],[8,6,7,5,2,3,9,0]),([w10,w9,w1,w0,w3],[7,5,6,8,3,1,0])]
noncomputable def s9_D4:=(BN (BN (BN (BN (BN (BN (BL s9_G4x0) (BL s9_G4x1)) (BL s9_G4x2)) (BL s9_G4x3)) (BN (BN (BL s9_G4x4) (BL s9_G4x5)) (BN (BL s9_G4x6) (BL s9_G4x7)))) (BN (BN (BL s9_G4x8) (BN (BL s9_G4x9) (BL s9_G4x10))) (BN (BN (BL s9_G4x11) (BN (BL s9_G4x12) (BL s9_G4x13))) (BN (BL s9_G4x14) (BL s9_G4x15))))) (BN (BN (BN (BN (BL s9_G4x16) (BL s9_G4x17)) (BN (BN (BL s9_G4x18) (BL s9_G4x19)) (BL s9_G4x20))) (BN (BN (BN (BL s9_G4x21) (BL s9_G4x22)) (BN (BL s9_G4x23) (BL s9_G4x24))) (BN (BN (BL s9_G4x25) (BL s9_G4x26)) (BN (BL s9_G4x27) (BL s9_G4x28))))) (BN (BN (BN (BN (BL s9_G4x29) (BL s9_G4x30)) (BL s9_G4x31)) (BL s9_G4x32)) (BN (BN (BN (BL s9_G4x33) (BL s9_G4x34)) (BN (BL s9_G4x35) (BL s9_G4x36))) (BN (BN (BL s9_G4x37) (BL s9_G4x38)) (BN (BL s9_G4x39) (BL s9_G4x40)))))))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x10 : K true s9_T s9_t 3 s9_D3 s9_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x11 : K true s9_T s9_t 3 s9_D3 s9_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x12 : K true s9_T s9_t 3 s9_D3 s9_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x13 : K true s9_T s9_t 3 s9_D3 s9_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x14 : K true s9_T s9_t 3 s9_D3 s9_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x15 : K true s9_T s9_t 3 s9_D3 s9_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x16 : K true s9_T s9_t 3 s9_D3 s9_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x17 : K true s9_T s9_t 3 s9_D3 s9_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x18 : K true s9_T s9_t 3 s9_D3 s9_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x19 : K true s9_T s9_t 3 s9_D3 s9_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x20 : K true s9_T s9_t 3 s9_D3 s9_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x21 : K true s9_T s9_t 3 s9_D3 s9_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x22 : K true s9_T s9_t 3 s9_D3 s9_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x23 : K true s9_T s9_t 3 s9_D3 s9_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x24 : K true s9_T s9_t 3 s9_D3 s9_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x25 : K true s9_T s9_t 3 s9_D3 s9_G4x25 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x26 : K true s9_T s9_t 3 s9_D3 s9_G4x26 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x27 : K true s9_T s9_t 3 s9_D3 s9_G4x27 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x28 : K true s9_T s9_t 3 s9_D3 s9_G4x28 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x29 : K true s9_T s9_t 3 s9_D3 s9_G4x29 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x30 : K true s9_T s9_t 3 s9_D3 s9_G4x30 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x31 : K true s9_T s9_t 3 s9_D3 s9_G4x31 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x32 : K true s9_T s9_t 3 s9_D3 s9_G4x32 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x33 : K true s9_T s9_t 3 s9_D3 s9_G4x33 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x34 : K true s9_T s9_t 3 s9_D3 s9_G4x34 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x35 : K true s9_T s9_t 3 s9_D3 s9_G4x35 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x36 : K true s9_T s9_t 3 s9_D3 s9_G4x36 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x37 : K true s9_T s9_t 3 s9_D3 s9_G4x37 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x38 : K true s9_T s9_t 3 s9_D3 s9_G4x38 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x39 : K true s9_T s9_t 3 s9_D3 s9_G4x39 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x40 : K true s9_T s9_t 3 s9_D3 s9_G4x40 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1)) (LL s9_B s9_W s9_I3 s9_C4x2)) (LL s9_B s9_W s9_I3 s9_C4x3)) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x4) (LL s9_B s9_W s9_I3 s9_C4x5)) (LN (LL s9_B s9_W s9_I3 s9_C4x6) (LL s9_B s9_W s9_I3 s9_C4x7)))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x8) (LN (LL s9_B s9_W s9_I3 s9_C4x9) (LL s9_B s9_W s9_I3 s9_C4x10))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x11) (LN (LL s9_B s9_W s9_I3 s9_C4x12) (LL s9_B s9_W s9_I3 s9_C4x13))) (LN (LL s9_B s9_W s9_I3 s9_C4x14) (LL s9_B s9_W s9_I3 s9_C4x15))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x16) (LL s9_B s9_W s9_I3 s9_C4x17)) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x18) (LL s9_B s9_W s9_I3 s9_C4x19)) (LL s9_B s9_W s9_I3 s9_C4x20))) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x21) (LL s9_B s9_W s9_I3 s9_C4x22)) (LN (LL s9_B s9_W s9_I3 s9_C4x23) (LL s9_B s9_W s9_I3 s9_C4x24))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x25) (LL s9_B s9_W s9_I3 s9_C4x26)) (LN (LL s9_B s9_W s9_I3 s9_C4x27) (LL s9_B s9_W s9_I3 s9_C4x28))))) (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x29) (LL s9_B s9_W s9_I3 s9_C4x30)) (LL s9_B s9_W s9_I3 s9_C4x31)) (LL s9_B s9_W s9_I3 s9_C4x32)) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x33) (LL s9_B s9_W s9_I3 s9_C4x34)) (LN (LL s9_B s9_W s9_I3 s9_C4x35) (LL s9_B s9_W s9_I3 s9_C4x36))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x37) (LL s9_B s9_W s9_I3 s9_C4x38)) (LN (LL s9_B s9_W s9_I3 s9_C4x39) (LL s9_B s9_W s9_I3 s9_C4x40)))))))
noncomputable def s9_G5x0:=[([w29,w1,w0,w2,w3],[0,6,1,8,3,7,4,5,2,19]),([w13,w1,w0,w2,w3],[0,8,6,3,1,5,4,7,2]),([w1,w0,w2,w20,w3],[0,7,5,3,1,8,4,6,2]),([w24,w1,w0,w2,w3],[0,5,1,7,3,6,4,8,2,17]),([w1,w0,w2,w3,w21],[0,8,7,6,5,2,3,16,4,1]),([w10,w1,w0,w2,w3],[0,7,5,6,8,2,1,4,3])]
noncomputable def s9_G5x1:=[([w28,w1,w0,w2,w3],[0,2,1,4,3,8,7,5,6,20]),([w1,w0,w31,w2,w3],[0,4,3,2,1,5,6,20,7,8]),([w14,w1,w0,w2,w3],[0,4,2,3,1,8,5,7,6]),([w16,w1,w0,w2,w3],[0,2,4,1,3,7,6,5,8]),([w18,w1,w0,w2,w3],[0,8,6,4,2,5,3,7,1]),([w25,w1,w0,w2,w3],[0,6,2,8,4,7,3,5,1,18]),([w1,w30,w0,w2,w3],[0,5,4,7,2,8,1,6,3,14]),([w12,w1,w0,w2,w3],[0,7,5,2,4,6,1,8,3]),([w1,w0,w7,w2,w3],[0,8,7,6,5,4,1,2,3,16])]
noncomputable def s9_G5x2:=[([w1,w0,w2,w32,w3],[0,8,3,6,1,5,2,19,7,4]),([w27,w1,w0,w2,w3],[0,6,2,8,4,5,1,7,3,18]),([w15,w1,w0,w2,w3],[0,5,7,4,2,8,3,6,1]),([w9,w1,w0,w2,w3],[0,5,7,8,6,4,3,2,1])]
noncomputable def s9_G5x3:=[([w17,w1,w0,w2,w3],[0,6,8,1,3,7,2,5,4]),([w1,w0,w2,w3,w11],[0,8,6,4,2,7,1,5,3]),([w1,w19,w0,w2,w3],[0,7,5,3,1,6,2,8,4]),([w26,w1,w0,w2,w3],[0,5,1,7,3,8,2,6,4,17]),([w1,w0,w2,w3,w33],[0,7,4,5,2,6,3,14,8,1])]
noncomputable def s9_D5:=(BN (BL s9_G5x0) (BN (BN (BL []) (BN (BL s9_G5x1) (BL s9_G5x2))) (BL s9_G5x3)))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LN (LN levelEmpty (LN (LL s9_B s9_W s9_I4 s9_C5x1) (LL s9_B s9_W s9_I4 s9_C5x2))) (LL s9_B s9_W s9_I4 s9_C5x3)))
noncomputable def s9_G6x0:=[([w1,w0,w2,w3],[0,8,6,7,5,4,2,3,1])]
noncomputable def s9_D6:=(BL s9_G6x0)
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 5 (rfl)
def stop_T : Nat := 0x1bfb1f001b0000001bfb1f001b00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,9,13),(3,0,8),(4,10,26),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff00000000ffffffff,5,[3,4,0,1,2]),(0xffff000000000000ffff,4,[3,0,1,2]),(0xcccccccc00000000cccccccc00000000,4,[0,2,3,4]),(0xcccc000000000000cccc00000000,3,[0,2,3]),(0x3030000030300000303000003030,3,[5,3,0]),(0x2222000022220000222200002222,3,[5,3,2]),(0xc000c000c000c000c000c000c000c00,3,[0,4,5]),(0x2020202020202020202020202020202,3,[3,5,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0,3,4,5]),(0x30303030303030303030303030303030,5,[3,5,0,4]),(0x22222222222222222222222222222222,5,[3,5,2,4]),(0xffff0000ffff0000ffff0000ffff,7,[5,0,1,3,2]),(0x44444444444444444444444444444444,7,[2,3,4,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,mkSlice (w:=34) stop_B s3_B s3_L rfl,mkSlice (w:=34) stop_B s4_B s4_L rfl,mkSlice (w:=4) stop_B s4_B s4_L rfl,mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSlice (w:=10) stop_B s4_B s4_L rfl,mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s5_B s5_L rfl,mkSlice (w:=4) stop_B s6_B s6_L rfl,mkSlice (w:=1) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=2) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (12,[(1,1,3),(0,0,4),(0,2,4)]))) (RL (12,[(0,0,1),(1,1,3)]))) (RN (RL (11,[(2,3,4)])) (RL (12,[(1,1,2),(2,1,2)])))) (RN (RN (RL (12,[(1,1,3),(3,2,4)])) (RL (12,[(3,0,1),(0,0,3)]))) (RN (RL (12,[(0,0,1)])) (RL (12,[(1,1,3),(2,1,3)]))))) (RN (RN (RN (RL (11,[(2,0,3)])) (RL (12,[(2,0,1),(3,4,3)]))) (RN (RL (12,[(0,1,3),(3,1,3)])) (RL (12,[(2,1,2),(2,4,3)])))) (RN (RN (RL (11,[(1,0,4)])) (RL (12,[(0,0,3),(1,4,1)]))) (RN (RL (12,[(3,0,3)])) (RL (12,[(1,2,3),(3,1,4)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (11,[(3,3,4),(1,5,1)]))) (RN (RL (11,[(3,3,4),(1,0,3)])) (RL (12,[(1,1,2),(1,4,3)])))) (RN (RN (RL (11,[(3,3,4)])) (RL (12,[(1,0,2),(2,4,3)]))) (RN (RL (12,[(2,0,2)])) (RL (12,[(2,1,3),(1,2,3)]))))) (RN (RN (RN (RL (11,[(0,3,4),(1,0,3)])) (RL (12,[(3,0,1),(1,4,2)]))) (RN (RL (12,[(2,1,3),(3,1,3)])) (RL (12,[(0,1,3),(2,1,3)])))) (RN (RN (RL (12,[(3,0,3),(1,4,1)])) (RL (12,[(1,0,3),(3,1,4)]))) (RN (RL (12,[(0,0,1),(3,4,3)])) (RL (12,[(2,1,2),(1,4,3),(3,2,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (12,[(1,1,3),(3,0,4),(3,2,4)]))) (RL (12,[(1,0,1),(0,4,3)]))) (RN (RL (12,[(3,2,3)])) (RL (12,[(1,1,2),(2,1,3)])))) (RN (RN (RL (11,[(0,3,4)])) (RL (12,[(1,0,2),(3,2,3)]))) (RN (RL (12,[(2,0,1)])) (RL (12,[(1,1,3),(0,2,4)]))))) (RN (RN (RN (RL (11,[(1,0,3)])) (RL (12,[(2,0,1),(1,1,3)]))) (RN (RL (12,[(1,1,3),(0,0,4)])) (RL (12,[(2,1,2),(2,1,3)])))) (RN (RN (RL (12,[(3,1,3)])) (RL (12,[(0,0,3),(1,4,2)]))) (RN (RL (12,[(0,0,1),(1,4,2)])) (RL (12,[(3,2,3),(1,4,1)])))))) (RN (RN (RN (RN (RL (8,[])) (RL (12,[(2,0,1),(1,4,2)]))) (RN (RL (12,[(2,0,3),(1,4,2)])) (RL (12,[(1,1,2),(3,4,3)])))) (RN (RN (RL (12,[(2,1,2),(1,3,4)])) (RL (12,[(2,0,2),(1,4,3)]))) (RN (RL (12,[(1,0,3)])) (RL (12,[(3,1,3),(1,4,2)]))))) (RN (RN (RN (RL (11,[])) (RL (12,[(3,0,1),(3,4,3)]))) (RN (RL (5,[])) (RL (12,[(0,1,3),(1,2,3)])))) (RN (RN (RL (7,[])) (RL (12,[(2,0,3),(1,4,1)]))) (RN (RL (12,[(0,0,1),(1,0,2)])) (RL (12,[(2,1,2),(2,1,3),(3,2,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (12,[(1,1,3),(0,0,4),(3,2,4)]))) (RL (12,[(1,0,1),(2,4,2)]))) (RN (RL (12,[(2,1,2)])) (RL (12,[(1,1,2),(1,1,3)])))) (RN (RN (RL (9,[(2,0,2)])) (RL (12,[(1,0,2),(0,1,4)]))) (RN (RL (12,[(1,0,1)])) (RL (12,[(1,1,3),(3,1,3)]))))) (RN (RN (RN (RL (8,[(2,1,3)])) (RL (12,[(2,0,1),(3,0,1)]))) (RN (RL (12,[(0,1,3),(1,1,3)])) (RL (12,[(2,1,2),(1,1,3)])))) (RN (RN (RL (12,[(2,1,3)])) (RL (12,[(0,0,3),(3,4,1)]))) (RN (RL (12,[(1,1,2)])) (RL (12,[(1,2,3),(3,2,3)])))))) (RN (RN (RN (RN (RL (2,[])) (RL (11,[(3,3,4),(3,5,2)]))) (RN (RL (12,[(1,0,2),(3,1,4)])) (RL (12,[(1,1,2),(2,4,3)])))) (RN (RN (RL (12,[(0,1,3)])) (RL (12,[(2,0,2),(1,4,1)]))) (RN (RL (12,[(0,0,3)])) (RL (12,[(2,1,3),(3,2,3)]))))) (RN (RN (RN (RL (10,[])) (RL (12,[(3,0,1),(1,4,3)]))) (RN (RL (12,[(0,1,3),(1,1,3),(3,4,5)])) (RL (12,[(0,1,3),(1,4,2)])))) (RN (RN (RL (12,[(3,0,3),(3,4,1)])) (RL (12,[(1,0,3),(3,2,4)]))) (RN (RL (12,[(0,0,1),(1,0,1)])) (RL (12,[(2,1,2),(3,4,3),(1,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (12,[(2,1,3),(1,1,3),(3,2,5)]))) (RL (12,[(1,0,1),(2,4,3)]))) (RN (RL (12,[(0,0,1),(2,1,3)])) (RL (12,[(1,1,2),(0,4,3)])))) (RN (RN (RL (12,[(1,1,3)])) (RL (12,[(1,0,2),(0,4,3)]))) (RN (RL (12,[(1,0,2)])) (RL (12,[(2,1,3),(1,4,2)]))))) (RN (RN (RN (RL (9,[(2,1,3)])) (RL (12,[(2,0,1),(2,1,3)]))) (RN (RL (12,[(1,1,3),(3,0,4)])) (RL (12,[(2,1,2),(3,2,3)])))) (RN (RN (RL (12,[(1,2,3)])) (RL (12,[(1,0,3),(0,1,4)]))) (RN (RL (12,[(0,0,1),(1,4,3)])) (RL (12,[(3,2,3),(3,4,1)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (12,[(2,0,1),(1,4,3)]))) (RN (RL (12,[(3,0,3),(1,4,2)])) (RL (12,[(2,1,2),(0,4,3)])))) (RN (RN (RL (11,[(1,3,4)])) (RL (12,[(2,0,2),(3,4,3)]))) (RN (RL (12,[(2,0,3)])) (RL (12,[(1,2,3),(0,1,4)]))))) (RN (RN (RN (RL (12,[(2,1,2),(2,3,4)])) (RL (12,[(3,0,1),(2,0,2)]))) (RN (RL (12,[])) (RL (12,[(0,1,3),(3,2,3)])))) (RN (RN (RL (12,[(3,0,1)])) (RL (12,[(2,0,3),(3,4,1)]))) (RN (RL (12,[(0,0,1),(3,0,3)])) (RL (12,[(0,1,3),(1,1,3),(3,2,5)])))))))))
def stop_t : Tabs := (132,71,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (35,34)) (RL (28,4))) (RL (44,4))) (RN (RL (41,57)) (RL (37,49)))) (RN (RN (RL (41,45)) (RL (44,52))) (RN (RL (11,3)) (RL (24,56))))) (RN (RN (RN (RN (RL (28,29)) (RL (9,5))) (RL (32,56))) (RN (RL (28,16)) (RL (25,13)))) (RN (RN (RL (37,5)) (RL (9,13))) (RN (RL (44,60)) (RL (9,29)))))) (RN (RN (RN (RN (RN (RL (44,45)) (RL (26,34))) (RL (9,45))) (RN (RL (37,53)) (RL (24,20)))) (RN (RN (RL (26,18)) (RL (8,56))) (RN (RL (25,29)) (RL (24,0))))) (RN (RN (RN (RN (RL (38,54)) (RL (25,16))) (RL (11,10))) (RN (RL (28,60)) (RL (12,14)))) (RN (RN (RL (25,17)) (RL (8,10))) (RN (RL (38,42)) (RL (8,4))))))) (RN (RN (RN (RN (RN (RN (RL (44,46)) (RL (37,29))) (RL (32,0))) (RN (RL (38,46)) (RL (36,52)))) (RN (RN (RL (26,58)) (RL (28,52))) (RN (RL (32,48)) (RL (12,4))))) (RN (RN (RN (RN (RL (28,30)) (RL (12,13))) (RL (24,16))) (RN (RL (37,45)) (RL (8,16)))) (RN (RN (RL (38,34)) (RL (33,5))) (RN (RL (37,13)) (RL (8,0)))))) (RN (RN (RN (RN (RN (RL (26,30)) (RL (24,60))) (RL (26,42))) (RN (RL (25,57)) (RL (9,1)))) (RN (RN (RL (26,10)) (RL (36,60))) (RN (RL (36,4)) (RL (24,48))))) (RN (RN (RN (RL (32,34)) (RL (28,56))) (RN (RL (28,20)) (RL (40,48)))) (RN (RN (RL (35,3)) (RL (40,0))) (RN (RL (33,45)) (RL (12,0)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w8,w35,w1,w0,w2,w101],[2,1,53,31,22,10,41,16,15,3,84,59,18]),([w8,w35,w1,w0,w2,w106],[32,4,2,1,22,10,44,16,15,18,66,59,3]),([w37,w1,w0,w2,w3,w118],[7,2,1,3,27,15,18,16,20,19,4,10,40]),([w1,w0,w2,w98,w4,w36],[2,1,11,30,19,10,13,3,37,32,4,7])]
noncomputable def stop_G5x1:=[([w8,w35,w1,w0,w7,w38],[2,1,10,7,3,8,16,15,18,53,84,54,59,13,32]),([w92,w0,w2,w3,w4,w36],[2,1,7,10,13,43,3,35,15,4,11,30]),([w92,w0,w2,w3,w4,w23],[2,1,7,3,36,35,15,10,13,4,11,19,21]),([w1,w94,w2,w3,w4,w36],[2,1,19,10,35,15,4,16,3,6,30,7,11]),([w1,w94,w2,w3,w4,w23],[2,1,19,36,3,35,15,10,13,4,11,21]),([w37,w1,w0,w2,w104,w5],[56,10,2,1,27,31,15,18,20,19,7,16,3]),([w1,w0,w93,w2,w4,w36],[2,1,19,48,15,35,3,23,37,16,31,11,7,44]),([w87,w0,w93,w2,w4,w5],[3,2,37,16,23,1,15,18,19,27,31,7]),([w37,w1,w0,w2,w3,w23],[73,3,35,7,1,15,20,19,36,21,40]),([w37,w131,w87,w2,w3,w5],[19,10,9,15,18,4,7,20,16,1])]
noncomputable def stop_G5x2:=[([w8,w35,w1,w0,w2,w104],[31,53,2,1,22,10,56,20,16,3,84,54,41,18])]
noncomputable def stop_G5x3:=[([w37,w1,w0,w93,w2,w5],[37,23,2,1,5,15,18,7,27,31,16,6]),([w87,w0,w2,w3,w4,w23],[3,2,7,1,35,15,10,13,19,4,25,14]),([w95,w131,w87,w3,w4,w5],[4,18,9,7,13,10,22,19,15,1,41])]
noncomputable def stop_G5x4:=[([w1,w0,w7,w4,w118,w34],[2,1,19,3,67,22,11,16,20,18,10,15,41,68,21,13]),([w1,w97,w2,w3,w4,w23],[2,1,19,3,35,15,10,13,7,4,11,21,44])]
noncomputable def stop_G5x5:=[([w1,w0,w2,w3,w23,w101],[2,1,3,53,15,10,13,19,36,4,11,21]),([w1,w0,w2,w3,w105,w23],[2,1,19,3,35,15,10,7,4,16,11,20,21,40,44]),([w1,w0,w379,w3,w4,w5],[2,1,9,19,10,13,15,4,3,7,11,21,44]),([w1,w0,w2,w3,w4,w441],[2,1,19,3,27,15,10,13,7,17,4,11,21]),([w1,w0,w2,w3,w4,w446],[2,1,19,36,10,13,3,27,15,4,11,30]),([w1,w0,w2,w3,w4,w435],[2,1,19,3,9,15,10,13,7,4,30,11]),([w1,w0,w96,w3,w4,w23],[2,1,19,3,35,15,10,46,7,4,11,21,40,44]),([w95,w1,w0,w3,w4,w23],[4,21,2,1,19,3,8,10,13,7,35,11,44]),([w1,w0,w2,w3,w23,w442],[2,1,3,53,15,10,19,36,4,11,20,21,40,16])]
noncomputable def stop_D5:=(BN (BL stop_G5x0) (BN (BL stop_G5x1) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BL []))))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)) levelEmpty)))))
noncomputable def stop_G6x0:=[([w1,w97,w2,w22,w3,w4,w5],[2,1,19,9,4,12,3,6,15,28,17,13,11,21,18,10,30])]
noncomputable def stop_G6x1:=[([w35,w1,w0,w2,w3,w101,w5],[3,2,4,11,12,14,29,1,10,8,5,6,41,81,16,54,43,0]),([w1,w0,w7,w3,w4,w118,w5],[2,1,19,12,3,34,27,73,15,6,16,11,18,31,14,10,0]),([w1,w0,w7,w3,w4,w202,w5],[2,1,10,13,3,17,27,15,25,6,45,26,4,18,40,7]),([w8,w1,w0,w2,w104,w4,w5],[3,31,27,56,22,25,48,62,1,16,18,7,89,54,10,19,41,33,0]),([w209,w1,w0,w2,w3,w4,w5],[75,3,2,14,7,27,22,5,6,12,1,10,16,18]),([w1,w0,w2,w414,w3,w4,w5],[77,3,19,9,28,15,4,1,16,17,2,7,6,21,10,43]),([w1,w0,w2,w415,w3,w4,w5],[77,3,19,9,28,15,4,1,16,17,12,2,6,21,10]),([w141,w1,w0,w2,w3,w4,w5],[72,19,3,75,8,2,1,14,4,12,16]),([w1,w0,w2,w383,w3,w4,w5],[81,3,19,23,18,2,8,1,16,17,77,7]),([w89,w1,w0,w133,w3,w4,w5],[3,17,2,7,1,28,8,35,9,14,10,6,11,12]),([w1,w0,w2,w22,w3,w105,w5],[2,1,19,53,12,3,34,6,15,9,17,16,4,11,21,18,10,42]),([w214,w1,w0,w2,w3,w4,w5],[73,24,3,7,9,10,1,8,14,19,16,2,17,75,20,61,35]),([w102,w1,w0,w2,w3,w4,w23],[74,5,1,6,11,24,10,7,2,14,36,13,35,20,16,0]),([w254,w1,w0,w2,w3,w4,w5],[74,5,1,6,4,13,9,11,2,17,7,77,15,32,42,43]),([w89,w1,w0,w2,w3,w4,w36],[3,2,11,7,17,1,28,8,30,0,9,10,13,6,4,35,23]),([w1,w0,w2,w127,w3,w4,w36],[2,1,19,10,13,3,8,11,30,26,7,4]),([w1,w0,w2,w127,w3,w4,w23],[2,1,19,3,8,11,13,10,33,26,7,4]),([w1,w0,w126,w2,w3,w4,w36],[2,1,5,11,17,10,13,7,24,6,8,4]),([w1,w0,w126,w2,w3,w4,w23],[2,1,5,11,36,7,10,13,24,6,8,4]),([w1,w0,w2,w22,w3,w4,w36],[2,1,19,9,4,15,6,3,30,28,17,7,16,11,18,10,72]),([w252,w1,w0,w2,w3,w4,w36],[3,2,11,17,7,1,8,28,30,35,84,10,13,6,4,68,23,0]),([w8,w1,w0,w2,w3,w4,w23],[3,2,9,7,12,1,8,5,6,33,4,16,11,10,48,46,18]),([w211,w1,w0,w2,w3,w4,w23],[74,1,8,11,3,7,2,33,36,19,13,14,10,16,0]),([w1,w0,w96,w22,w3,w4,w5],[2,1,19,9,4,12,3,6,15,34,17,16,11,21,18,10,30]),([w95,w1,w0,w22,w3,w4,w5],[4,2,1,19,9,12,3,6,21,28,17,11,13,8,18,10,30]),([w110,w1,w0,w2,w3,w4,w5],[3,2,9,17,4,7,1,6,5,18,11,10,16,8,14,30,33,12])]
noncomputable def stop_G6x2:=[([w35,w1,w0,w2,w3,w106,w5],[4,11,2,1,5,9,12,6,7,10,44,81,16,15,32,54,43,0]),([w10,w1,w0,w2,w3,w4,w36],[3,2,17,10,13,7,1,94,35,15,0,14,30,4,11,32]),([w10,w1,w0,w2,w3,w4,w23],[3,2,36,19,10,13,1,87,35,15,0,14,33,4,11,21]),([w10,w1,w0,w2,w132,w4,w5],[7,10,13,2,1,15,32,4,18,22,11,19,31,24,41,3,37]),([w37,w1,w0,w2,w3,w38,w5],[73,15,27,7,3,10,1,19,20,0,17,16,2,8,18,59]),([w1,w0,w2,w3,w4,w118,w34],[2,1,19,27,36,3,34,22,20,16,0,4,18,10,40,89,30,11,13]),([w143,w1,w0,w2,w3,w4,w5],[74,5,1,6,4,10,13,11,9,2,17,77,15,32]),([w89,w87,w0,w2,w3,w4,w5],[72,3,7,2,15,13,8,17,1,18,23,9,0]),([w87,w0,w2,w22,w3,w4,w5],[3,2,7,9,4,17,1,16,6,15,28,25,14,18,10,30,12])]
noncomputable def stop_G6x3:=[([w8,w89,w1,w0,w7,w4,w5],[37,1,2,4,12,18,3,6,72,8,11,15,32,19,28,13]),([w8,w35,w1,w0,w7,w2,w4],[2,1,5,10,18,31,6,84,23,48,8,12,0,33,13,37,32]),([w1,w0,w380,w2,w3,w4,w5],[74,2,1,14,17,3,8,12,4,28,26,10,42])]
noncomputable def stop_G6x4:=[([w1,w0,w2,w4,w101,w5,w34],[84,5,6,27,10,11,1,15,31,22,2,18,21,37,30,16]),([w141,w1,w0,w2,w4,w5],[79,81,75,44,1,11,3,15,8,2,72,19,12,16,48]),([w1,w0,w93,w2,w4,w88,w5],[2,1,28,27,14,23,3,17,12,8,16,18,37]),([w1,w0,w93,w2,w4,w203,w5],[2,1,5,27,31,13,23,8,12,15,29,16,41,18,37]),([w110,w1,w0,w2,w4,w5],[117,77,15,9,17,4,5,33,18,7,2,3,6,42,1,8,48])]
noncomputable def stop_G6x5:=[([w9,w92,w0,w3,w4,w5],[72,89,26,16,10,3,5,21,2,47,7,32,12,11,8]),([w1,w0,w2,w4,w106,w5,w34],[2,1,32,4,11,10,25,19,22,7,18,20,3,15,21,41,66,75,16]),([w8,w10,w1,w0,w2,w4,w91],[2,1,10,4,37,16,32,18,25,13,22,19,42,15,31,3,48,7,12]),([w6,w1,w0,w2,w200,w4,w5],[74,3,9,1,19,18,4,15,10,22,11,7,16,41,20,21]),([w6,w152,w1,w0,w2,w4,w5],[74,3,4,11,18,10,13,1,15,22,19,27,7,32,41,21]),([w6,w1,w0,w2,w98,w4,w5],[74,5,6,4,10,9,11,3,2,15,56,1,21,16,67,37,0])]
noncomputable def stop_G6x6:=[([w130,w1,w0,w7,w3,w4,w5],[3,6,10,13,9,4,31,15,5,2,7,1,18]),([w8,w1,w0,w7,w4,w38,w5],[2,1,11,48,4,22,25,7,3,13,19,8,15,10,16,32,37,0]),([w8,w92,w0,w2,w3,w4,w5],[81,3,7,12,2,22,5,6,9,4,11,10,1,16,48]),([w35,w92,w0,w2,w3,w4,w5],[5,1,6,4,11,22,9,2,7,16,12,10,43]),([w8,w146,w1,w0,w2,w4,w5],[3,2,32,4,5,6,37,12,16,13,11,30,1]),([w87,w0,w2,w3,w4,w38,w5],[3,2,16,15,18,1,10,8,7,13,19,25,27,49,9,17]),([w289,w0,w2,w98,w4,w5],[72,89,7,13,10,100,12,3,5,15,32,22])]
noncomputable def stop_G6x7:=[([w1,w94,w2,w22,w3,w4,w5],[2,1,19,9,4,12,3,6,15,28,17,16,11,21,22,10,30]),([w9,w1,w0,w3,w193,w4,w5],[2,1,17,5,4,9,32,6,21,12,11,8,10]),([w1,w0,w2,w3,w4,w448,w5],[2,1,17,28,9,15,3,12,14,16,8,23,24,29,41]),([w1,w0,w2,w3,w4,w449,w5],[2,1,10,9,15,16,3,25,4,6,14,8,17,29,7]),([w1,w0,w2,w3,w4,w203,w5],[74,2,1,5,27,14,12,8,29,13,10,15,7]),([w1,w0,w2,w3,w4,w23,w36],[73,5,4,15,2,1,19,6,14,8,17,36,10,0])]
noncomputable def stop_G6x8:=[([w1,w0,w7,w3,w199,w4,w5],[2,1,19,12,3,34,9,4,15,31,6,16,18,10]),([w8,w1,w0,w93,w2,w4,w5],[3,2,31,27,37,12,5,6,1,22,11,23,18,16,33]),([w8,w1,w0,w7,w181,w4,w5],[6,1,19,8,4,22,12,3,48,13,37,51,69,11,23,32]),([w1,w0,w2,w3,w21,w4,w36],[2,1,19,10,3,13,8,26,16,30,7,35,31,14,11,41]),([w1,w0,w2,w3,w21,w4,w23],[2,1,19,3,8,36,13,10,26,16,35,33,51,14,11]),([w92,w0,w2,w22,w3,w4,w5],[2,1,7,9,4,3,6,12,15,34,17,16,11,21,22,10,30]),([w103,w1,w0,w134,w3,w4,w5],[3,16,40,14,9,17,1,26,27,4,15,11,12,7,13,18]),([w1,w0,w100,w134,w3,w4,w5],[2,1,19,3,40,16,9,14,17,7,27,4,15,11,13,18]),([w8,w6,w1,w0,w2,w88,w5],[72,41,3,28,2,9,12,1,15,4,44,11,59,18,16,7,37]),([w8,w6,w1,w0,w2,w4,w23],[74,5,6,4,1,9,2,16,11,3,13,10,12,18,44,72])]
noncomputable def stop_G6x9:=[([w1,w0,w133,w3,w4,w38,w5],[2,1,10,16,3,19,8,9,14,7,27,21,13,11,53,65,17]),([w1,w0,w2,w3,w4,w444,w5],[73,27,52,19,3,10,1,2,16,18,7,8,20,41,17]),([w1,w0,w2,w3,w135,w38,w5],[73,15,53,12,2,3,19,1,10,13,7,8,18,54]),([w253,w1,w0,w3,w4,w5],[77,76,5,11,4,7,17,3,14,35,1,40,9,24,15,18,2,6,46]),([w6,w1,w0,w2,w3,w136,w5],[72,29,3,28,19,15,2,1,12,9,41,16,4,11,21])]
noncomputable def stop_G6x10:=[([w8,w1,w94,w2,w3,w4,w5],[81,3,7,22,5,12,2,9,4,6,11,10,1,16,33]),([w35,w1,w94,w2,w3,w4,w5],[5,1,6,4,11,22,9,2,7,16,12,10,43]),([w35,w1,w0,w2,w22,w3,w38],[7,2,1,3,8,16,29,53,12,20,15,40,21,61,18,43,54]),([w8,w35,w1,w0,w2,w3,w38],[2,1,4,12,7,3,10,22,16,8,20,0,82,40,11,43,13,41,61]),([w37,w89,w1,w0,w2,w3,w5],[72,7,3,2,11,17,23,8,1,18,13,9,5,0]),([w37,w1,w0,w2,w22,w3,w5],[77,5,19,9,12,4,15,2,6,17,3,1,21,10]),([w110,w1,w0,w2,w22,w3,w4],[3,7,17,1,9,6,4,2,30,16,10,11,8,60,33]),([w37,w1,w0,w2,w22,w3,w4],[73,5,4,20,15,2,6,9,10,11,7,30]),([w210,w37,w1,w0,w2,w3,w5],[72,73,3,11,20,2,1,8,19,18,0,10,7,13,68]),([w8,w110,w1,w0,w2,w3,w4],[3,2,9,7,4,17,1,6,33,5,12,10,30,18,16,8,48])]
noncomputable def stop_G6x11:=[([w35,w1,w0,w7,w3,w38,w5],[2,1,7,10,3,8,29,14,12,20,19,16,53,15,18,61,40,0]),([w1,w0,w7,w98,w4,w5],[72,76,3,19,13,4,11,5,32,10,12,25,31]),([w6,w92,w0,w2,w3,w4,w5],[5,6,4,10,9,1,2,15,16,3,0,25,17,11,21,7,37]),([w9,w1,w0,w3,w4,w106,w5],[2,1,16,10,5,4,9,32,6,21,11,8,17]),([w9,w1,w0,w3,w4,w204,w5],[10,46,2,1,4,45,21,3,64,8,7,19,11,17]),([w1,w0,w2,w413,w3,w4,w5],[2,1,19,10,27,14,16,3,29,8,25,11,7,20]),([w1,w0,w2,w384,w3,w4,w5],[2,1,19,10,9,15,18,4,6,3,26,16,77,13]),([w1,w0,w2,w416,w3,w4,w5],[2,1,19,34,9,11,3,23,14,17,8,7,16,24]),([w8,w6,w90,w1,w0,w2,w4],[72,74,5,15,33,4,16,28,9,3,42,18,6,44])]
noncomputable def stop_G6x12:=[([w1,w0,w2,w3,w431,w4,w5],[2,1,19,12,28,3,16,15,18,9,4,6]),([w6,w1,w94,w2,w3,w4,w5],[5,6,4,10,9,1,2,15,16,3,0,25,17,11,21,7,37]),([w35,w1,w0,w2,w104,w3,w5],[4,2,1,14,7,3,10,29,8,20,19,16,12,54,11,43,0]),([w6,w1,w0,w93,w2,w4,w5],[74,5,6,4,16,23,11,45,3,2,1,56,15,21,0]),([w140,w1,w0,w93,w2,w4,w5],[74,5,6,31,45,16,23,1,3,2,15,29,11,7,37,0])]
noncomputable def stop_G6x13:=[([w216,w1,w0,w2,w3,w5],[73,72,83,11,5,9,12,15,19,10,20]),([w6,w144,w1,w0,w2,w3,w5],[73,5,4,15,12,6,2,9,7,3,11,10,16,21]),([w37,w1,w0,w2,w3,w5],[88]),([w6,w35,w1,w0,w2,w3,w36],[73,5,4,15,43,9,7,19,20,10,3,12,11,16,21]),([w6,w37,w1,w0,w2,w3,w5],[73,5,4,6,15,2,9,10,3,17,11,7,16,21,0]),([w6,w37,w1,w0,w2,w3,w36],[73,5,4,6,15,2,35,3,17,11,16,21,0]),([w37,w1,w0,w2,w3,w36],[73,196,5,4,6,11,8,30,1,17,14,10,82,7,23]),([w6,w35,w1,w0,w2,w3,w23],[7,3,6,4,1,80,9,2,10,11,5,43,44,15,20,21,40,0]),([w110,w1,w0,w2,w3,w4],[72,117,13,9,17,33,7,3,10,5,2,6,4,30,48,42]),([w37,w1,w0,w96,w3,w5],[73,72,201,19,9,23,5,11,6,18,12,1,8])]
noncomputable def stop_G6x14:=[([w37,w1,w97,w2,w3,w5],[73,72,88,19,9,15,23,5,18,12]),([w37,w95,w1,w0,w3,w5],[73,72,202,21,17,9,5,4,12,6,2,1,14])]
noncomputable def stop_G6x15:=[([w1,w0,w2,w104,w4,w5,w34],[84,27,2,1,10,3,19,62,20,25,31,22,7,18,89,41,30,11,16,0]),([w1,w0,w2,w3,w4,w23,w99],[2,1,19,12,15,3,8,33,13,39,47,9,14,4,30,10]),([w1,w0,w2,w3,w4,w23,w34],[73,74,1,3,19,8,36,0,14,35,87,2,16]),([w1,w0,w2,w3,w4,w23,w447],[2,1,19,36,11,3,8,33,39,47,13,46,14,4,30,10])]
noncomputable def stop_G6x16:=[([w89,w1,w0,w7,w4,w5,w34],[1,2,37,5,12,8,81,23,15,18,32,10,11,6,41,30,21,54]),([w8,w1,w0,w7,w2,w4,w91],[10,2,1,37,16,23,3,8,25,19,13,22,48,7,32,41,33,12]),([w130,w35,w1,w0,w2,w3,w5],[79,11,1,10,26,6,12,5,2,4,9,18]),([w1,w0,w2,w4,w450,w5],[72,79,11,41,10,13,5,2,3,15,17,32,4,12,18]),([w8,w6,w35,w1,w0,w2,w3],[73,5,4,6,12,8,1,14,82,11,3,2,61,44,72]),([w131,w87,w2,w3,w4,w5,w34],[9,19,4,22,88,20,7,18,10,0,31,102,41,30,15,36,118,16]),([w37,w87,w0,w2,w3,w5],[73,72,5,15,19,23,9,18,12,6,4,20,0])]
noncomputable def stop_G6x17:=[([w8,w1,w0,w2,w4,w101,w5],[2,1,5,27,31,6,22,29,11,25,16,10,18,37,33,0]),([w1,w94,w2,w3,w4,w5,w91],[2,1,9,15,4,39,22,6,25,19,55,45,3,7,10,36,12,16]),([w143,w1,w0,w2,w98,w4,w5],[74,5,6,4,10,13,32,11,1,2,15,37,21,0]),([w1,w0,w93,w2,w4,w5,w34],[74,2,1,27,19,31,12,3,81,22,89,0,101,18]),([w6,w1,w0,w2,w4,w23,w34],[74,5,6,4,11,10,35,3,2,1,15,42,36,30,21,66,44,16]),([w1,w0,w2,w4,w23,w34],[73,197,75,19,15,3,30,33,2,1,8,37,10,16]),([w6,w35,w1,w0,w2,w22,w3],[16,3,6,4,1,72,9,2,73,43,15,5,11,21]),([w37,w1,w0,w2,w22,w3],[72,199,13,9,73,5,15,17,6,2,4,3,10,30]),([w8,w37,w1,w0,w2,w3],[73,72,203,13,22,20,9,3,12,23,11,31])]
noncomputable def stop_G6x18:=[([w1,w0,w7,w4,w38,w5,w34],[2,1,19,10,3,11,8,25,7,20,22,4,15,32,21,37,84,31,16,0]),([w92,w0,w2,w3,w4,w5,w91],[2,1,9,15,4,39,22,55,7,25,26,45,3,10,36,12,16]),([w8,w1,w0,w2,w4,w106,w5],[32,4,2,1,11,48,25,7,18,19,22,16,15,10,3,41,13,0]),([w8,w35,w10,w1,w0,w2,w4],[2,1,5,4,32,18,6,108,10,22,42,16,13,37,31,12,0]),([w8,w148,w1,w0,w2,w4,w5],[3,4,12,19,32,22,16,25,62,18,13,1,11,10,31,48]),([w8,w1,w0,w2,w98,w4,w5],[3,2,32,37,4,5,6,18,12,22,11,10,1,31,44,13,16])]
noncomputable def stop_G6x19:=[([w1,w0,w2,w3,w4,w436,w5],[2,1,19,12,28,3,9,14,15,6,24,13,11,46,42,75,10]),([w1,w0,w2,w3,w4,w437,w5],[2,1,10,9,15,4,13,25,3,6,19,7,21,17,75,16]),([w95,w87,w0,w3,w4,w5],[72,73,19,5,22,13,9,18,14,10,2,7,0])]
noncomputable def stop_G6x20:=[([w146,w1,w0,w2,w3,w4,w5],[3,2,9,17,16,7,24,4,5,6,13,1,18,11,8,51,30,12]),([w9,w1,w0,w2,w3,w4,w36],[3,2,7,16,17,10,39,47,18,13,30,4,11,14,32]),([w9,w1,w0,w2,w3,w4,w23],[3,2,7,16,36,1,8,10,39,47,19,14,4,11,33,21,13]),([w230,w1,w0,w2,w3,w4,w5],[3,2,9,25,4,17,16,7,5,6,11,13,1,15,32,30,43]),([w215,w1,w0,w2,w3,w4,w5],[5,6,4,11,9,18,3,2,10,1,16,7,77,13,15]),([w1,w0,w100,w2,w3,w4,w36],[2,1,19,15,18,3,10,6,17,16,27,7,4,35,13,46]),([w1,w0,w381,w2,w3,w4,w36],[2,1,19,15,30,3,6,17,10,16,27,7,4,11,35,13,46]),([w6,w87,w0,w2,w3,w4,w5],[73,5,4,6,15,2,9,10,3,16,17,11,14,0]),([w87,w0,w96,w3,w4,w5],[102,7,18,10,9,4,15,3,16,2,12,1,5,6,8,14]),([w87,w0,w2,w3,w117,w5],[118,4,10,18,7,17,25,3,14,2,13,1,8,5,6,12])]
noncomputable def stop_G6x21:=[([w1,w0,w2,w22,w3,w4,w206],[2,1,19,9,12,3,28,14,16,23,15,6,11,17,18,10,30]),([w8,w153,w1,w0,w2,w3,w4],[3,2,4,7,12,1,8,5,6,16,33,10,35,23,11,28,18,31]),([w8,w6,w35,w1,w0,w2],[73,198,12,5,22,4,6,9,15,44,72,80,66,42,3,2,1,8]),([w8,w1,w0,w2,w3,w4,w201],[72,74,20,4,1,8,2,19,3,10,40,7,33,48,16])]
noncomputable def stop_G6x22:=[([w1,w0,w2,w3,w4,w443,w5],[73,27,52,19,12,3,1,28,16,18,2,6]),([w6,w1,w97,w2,w3,w4,w5],[73,5,4,6,24,2,9,10,3,15,13,17,0]),([w1,w97,w96,w3,w4,w5],[102,77,5,9,10,7,18,15,4,46,1,17,14]),([w1,w97,w2,w3,w117,w5],[79,77,9,10,19,54,1,3,13,17,52,7,14])]
noncomputable def stop_G6x23:=[([w6,w1,w0,w2,w3,w101,w5],[3,2,4,7,10,1,29,15,79,16,6,53,27,11,19,21,49,46,0]),([w114,w1,w0,w3,w4,w5],[72,76,26,16,3,31,10,4,5,9,32,19,21,12]),([w1,w0,w7,w2,w3,w4,w36],[2,1,19,10,3,13,8,29,23,14,7,4,30,31,11,17]),([w1,w0,w7,w2,w3,w4,w23],[2,1,19,3,8,36,23,16,4,33,80,51,11,14,0]),([w1,w0,w7,w2,w132,w4,w5],[2,1,15,19,10,13,3,22,56,8,11,75,7,32,41,51,31,37]),([w208,w1,w0,w2,w3,w4,w5],[74,3,2,4,10,11,39,45,19,55,15,7,18,17,77,46,16]),([w212,w1,w0,w2,w3,w4,w5],[73,5,4,15,6,2,9,10,3,16,17,75,11,21]),([w213,w1,w0,w2,w3,w4,w5],[5,6,4,11,9,10,58,3,2,16,1,17,13,75]),([w142,w1,w0,w2,w3,w4,w5],[73,5,4,15,6,2,9,10,3,16,17,75,11,21]),([w6,w1,w0,w2,w3,w105,w5],[73,5,4,15,6,2,9,7,3,10,17,11,21,16,0]),([w142,w1,w0,w2,w3,w105,w5],[73,5,4,6,15,2,9,10,3,16,17,11,21,0]),([w140,w1,w0,w2,w3,w4,w5],[74,5,6,4,10,1,15,2,45,16,3,29,77,11,21,46]),([w6,w1,w0,w2,w3,w88,w36],[2,35,1,3,10,16,4,6,73,15,19,36,11,7,21,49]),([w6,w1,w0,w2,w3,w23,w88],[3,1,6,35,10,13,4,74,2,15,19,17,11,7,21,49]),([w6,w1,w0,w2,w3,w4,w452],[73,5,4,6,15,2,9,10,3,16,17,75,11,21]),([w6,w1,w0,w2,w3,w4,w440],[74,5,6,4,10,13,35,15,3,2,1,17,77,11,21]),([w120,w1,w0,w127,w3,w4,w5],[5,2,10,1,27,6,15,7,3,16,9,18,29,35,4,11,21,17,46,44,0]),([w120,w1,w0,w2,w3,w4,w36],[5,6,1,27,2,15,17,10,3,7,16,35,30,29,4,11,21,46,0]),([w120,w1,w0,w2,w3,w4,w23],[5,6,1,27,15,10,13,2,3,36,7,0,35,33,4,11,21]),([w6,w1,w0,w2,w3,w4,w451],[73,5,4,6,15,2,35,10,3,16,17,75,11,21]),([w6,w1,w0,w2,w3,w4,w445],[74,5,6,4,10,1,2,45,15,16,3,36,77,11,21,46]),([w119,w1,w0,w126,w3,w4,w5],[3,47,10,27,11,19,39,2,4,15,7,16,9,25,17,45,21,49,46,44,0]),([w119,w1,w0,w2,w3,w4,w36],[3,2,11,30,19,39,10,13,47,7,35,84,17,49,4,0]),([w119,w1,w0,w2,w3,w4,w23],[3,2,11,19,16,39,47,10,13,15,7,4,35,25,36,21,49,44,0]),([w6,w1,w0,w2,w3,w205,w5],[74,2,3,9,29,1,15,10,16,4,6,11,21]),([w129,w1,w0,w2,w3,w4,w36],[5,6,4,9,1,2,15,30,3,16,10,18,17,11,0]),([w90,w1,w0,w2,w3,w4,w36],[3,2,4,17,14,1,7,8,10,20,30,16,11,25,36]),([w6,w1,w0,w2,w3,w135,w5],[3,6,4,7,10,1,9,2,15,74,16,12,5,43,11,21]),([w128,w1,w0,w2,w3,w4,w23],[3,2,4,11,45,16,19,39,10,55,15,7,13,25,12,21,44,0]),([w6,w1,w0,w96,w3,w4,w5],[73,5,4,6,15,2,9,10,3,16,17,11,21,0]),([w6,w95,w1,w0,w3,w4,w5],[73,5,4,6,21,2,9,10,3,13,17,11,1,0]),([w1,w0,w96,w3,w117,w5],[73,200,17,54,5,4,23,1,2,8,14,7,16,18]),([w95,w1,w0,w3,w117,w5],[79,77,9,10,19,1,3,13,14,17,18,22,7])]
noncomputable def stop_G6x24:=[([w137,w90,w1,w0,w2,w3,w4],[4,7,3,17,10,1,14,20,25,15,35,16,34,13,36,18]),([w139,w6,w1,w0,w2,w3,w23],[4,3,1,6,80,35,10,7,2,15,19,49,44,17,11,20,21,40,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL []) (BN (BL stop_G6x0) (BL stop_G6x1))) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BL stop_G6x4) (BL stop_G6x5))) (BN (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BN (BL stop_G6x8) (BL stop_G6x9))) (BL stop_G6x10))) (BN (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BN (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BL stop_G6x15)) (BL stop_G6x16))) (BN (BN (BL stop_G6x17) (BL stop_G6x18)) (BN (BN (BN (BL stop_G6x19) (BL stop_G6x20)) (BL stop_G6x21)) (BN (BN (BL stop_G6x22) (BL stop_G6x23)) (BL stop_G6x24))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN levelEmpty (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1))) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9))) (LL stop_B stop_W stop_I5 stop_C6x10))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14)) (LL stop_B stop_W stop_I5 stop_C6x15)) (LL stop_B stop_W stop_I5 stop_C6x16))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20)) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23)) (LL stop_B stop_W stop_I5 stop_C6x24))))))
noncomputable def stop_G7x0:=[([w10,w1,w0,w2,w3,w4,w5,w91],[3,2,26,23,9,52,39,77,74,38,4,55,0,45,99,14,18,50,5,25,6,32,36,12,28])]
noncomputable def stop_G7x1:=[([w102,w89,w1,w0,w3,w4,w5],[77,74,76,4,9,17,1,3,7,14,75,27,18,25,0,21,20,2])]
noncomputable def stop_G7x2:=[([w1,w0,w7,w2,w22,w3,w4,w5],[72,3,29,2,8,28,1,26,76,5,12,4,24,75,51,52,14,81,0]),([w207,w1,w0,w2,w3,w4,w5],[73,76,139,12,26,5,9,24,4,72,1,14,75,34]),([w137,w1,w0,w2,w3,w4,w5],[73,156,24,17,5,4,2,1,34,79,8,25,72,14,0,6,78,12,7,43]),([w144,w1,w0,w2,w3,w4,w5],[73,79,165,25,20,4,5,6,2,9,12,0,72,7,1,14,59,13]),([w1,w0,w2,w133,w3,w4,w5],[72,167,13,9,7,73,2,5,6,24,14,12,0,1,20,75]),([w6,w89,w1,w0,w2,w3,w4,w5],[74,1,8,4,5,6,13,0,7,3,2,45,26,24,23,17,9,20,51,35]),([w138,w1,w0,w2,w3,w4,w5],[73,173,4,5,11,2,72,7,12,8,6,1,14,18,13,79,74]),([w139,w1,w0,w2,w3,w4,w5],[72,74,174,8,14,17,3,4,75,1,2,18,7,13,11,33]),([w6,w1,w0,w2,w127,w3,w4,w5],[79,1,20,6,8,11,7,26,5,0,3,72,2,9,13,4]),([w6,w1,w0,w126,w2,w3,w4,w5],[72,13,5,6,8,7,11,3,24,0,79,2,9,15,4,20]),([w6,w1,w0,w2,w22,w3,w4,w5],[74,3,2,9,7,1,4,6,80,13,15,0,73,5,17,11,21,42]),([w37,w1,w0,w2,w3,w4,w5],[73,88,4,5,11,72,6,82,8,23,1,14,0,18,79])]
noncomputable def stop_G7x3:=[([w1,w0,w2,w388,w3,w4,w5],[72,74,150,76,26,25,18,3,27,5,9,36,20]),([w9,w1,w0,w2,w22,w3,w4,w5],[72,3,26,28,2,47,76,1,17,24,14,39,4,25,8,21,49,18,12]),([w35,w1,w0,w2,w3,w38,w5],[83,154,25,73,53,1,5,12,20,0,29,19,79,78,6,8,18,43]),([w103,w1,w0,w2,w22,w3,w4,w5],[72,74,3,2,26,25,58,13,79,6,27,17,7,4,18,12]),([w226,w1,w0,w2,w22,w3,w4,w5],[75,3,2,17,7,9,11,24,1,5,6,34,83,13,8,81,20,30])]
noncomputable def stop_G7x4:=[([w6,w10,w1,w0,w2,w3,w4,w5],[5,6,28,4,9,50,1,23,2,0,95,38,3,105,25,29,14,26,8,21,59]),([w148,w1,w0,w2,w3,w4,w5],[72,109,76,92,50,28,25,5,3,9,12,85,14,77,75,0]),([w152,w1,w0,w2,w3,w4,w5],[72,161,13,74,7,27,3,14,2,6,22,12,5,20,0,77]),([w1,w0,w2,w22,w3,w4,w5,w99],[2,1,19,12,47,3,52,39,9,14,72,28,17,24,25,46,4,18,42]),([w89,w1,w0,w2,w3,w4,w5,w34],[72,74,8,7,1,4,0,17,2,3,18,23,111,83,9,78,12,13]),([w1,w0,w2,w22,w3,w4,w5,w34],[77,74,2,3,19,9,0,17,1,112,14,75,7,8,20,16])]
noncomputable def stop_G7x5:=[([w10,w1,w0,w2,w4,w5,w34],[72,146,50,22,32,3,38,60,5,108,4,12,76,25,6,81,31,75,42,2,0]),([w1,w0,w2,w98,w4,w5],[100,76,74,20,13,1,32,7,72,0,25,24,5,4,75,18]),([w1,w0,w2,w4,w88,w5,w34],[73,72,169,2,17,24,20,3,8,31,32,80,1,71,29,42,51,7,36,30,13]),([w1,w0,w2,w22,w4,w5,w34],[77,74,113,2,15,9,75,72,3,18,7,24,5,8,6,4,56,16,0])]
noncomputable def stop_G7x6:=[([w8,w1,w0,w7,w2,w3,w4,w5],[72,3,29,2,8,28,76,5,12,26,1,52,4,22,77,31,81,14,0]),([w35,w1,w0,w7,w2,w3,w4,w5],[5,1,6,8,14,25,73,75,12,0,57,72,76,26,28,4,24,31,23,38,43]),([w102,w6,w1,w0,w2,w3,w4,w5],[73,5,24,2,6,7,9,14,0,20,3,4,80,13,17,1,26,35,34]),([w8,w6,w1,w0,w2,w3,w4,w5],[73,5,4,2,6,0,7,9,13,80,74,3,1,14,20,17,8]),([w8,w90,w1,w0,w2,w3,w4,w5],[77,75,5,1,8,4,14,6,7,12,10,16,0])]
noncomputable def stop_G7x7:=[([w1,w0,w2,w3,w4,w101,w5],[78,90,130,23,24,5,28,1,6,8,0,27,14,29,75,77,76]),([w1,w0,w2,w3,w4,w5,w454],[73,143,78,29,5,38,28,2,22,12,8,4,72,1,6,14,26,75]),([w1,w0,w2,w3,w4,w438,w5],[72,76,148,28,22,3,24,17,27,12,5,23,51,9,75,77]),([w1,w0,w2,w3,w4,w5,w455],[73,72,76,149,24,9,17,5,14,1,57,4,36,80,0]),([w1,w0,w2,w3,w4,w5,w453],[79,158,77,25,19,12,4,72,9,13,2,1,5,6,14,0]),([w1,w0,w2,w3,w4,w105,w5],[73,78,110,24,5,34,20,2,4,1,8,6,72,0,14]),([w6,w1,w0,w2,w3,w4,w5,w36],[73,5,4,6,15,2,9,82,0,3,7,17,74,11,21,13]),([w1,w0,w2,w3,w4,w5,w36],[73,94,17,4,5,11,2,0,1,8,14,80,6,18,7,72,79,82,43,13]),([w6,w1,w0,w2,w3,w4,w23,w5],[74,1,8,14,7,3,2,0,9,80,73,5,6,4,12,15,72,13]),([w1,w0,w2,w3,w4,w23,w5],[87,75,80,1,14,5,8,4,6,0,11,26,24,72,7,79,12,18,33,13]),([w1,w0,w2,w3,w4,w205,w5],[74,181,24,13,5,20,4,1,6,8,11,14,17,72,29,79,73,7,0]),([w1,w0,w2,w3,w4,w135,w5],[73,187,13,11,5,4,2,10,1,8,14,6,18,12,72,0,79,74,7]),([w1,w0,w2,w3,w420,w4,w5],[72,73,194,2,17,4,80,3,85,20,8,1,31,32,78,76,37,30,16,36,0])]
noncomputable def stop_G7x8:=[([w8,w1,w0,w7,w2,w4,w5],[81,107,29,3,12,2,0,5,22,6,31,72,28,38,52,76,8,4,75,33]),([w6,w1,w0,w2,w3,w21,w4,w5],[5,6,28,1,8,4,9,92,23,3,2,24,26,34,0,22,29,51,14,65,50]),([w103,w9,w1,w0,w3,w4,w5],[72,79,151,76,21,22,17,3,27,5,12,9,25]),([w9,w1,w0,w100,w3,w4,w5],[72,152,76,22,21,20,17,3,34,27,5,14,12,9,25,49,0]),([w1,w0,w2,w3,w200,w4,w5],[72,160,9,74,26,34,3,22,20,4,2,5,78,75,0,1,8,6,14,77]),([w1,w0,w2,w3,w98,w4,w5],[72,100,76,13,7,74,9,0,1,12,5,20,85,14,77]),([w8,w6,w1,w0,w2,w4,w5],[73,178,4,5,15,9,13,22,26,80,0,6,81,24,20,3,2,56,33,1,8,7,34]),([w8,w90,w1,w0,w2,w4,w5],[77,74,116,15,22,19,2,75,3,24,1,8,17,10,81,31,16,0])]
noncomputable def stop_G7x9:=[([w8,w1,w0,w100,w2,w3,w4,w5],[81,77,5,22,75,7,2,3,12,6,27,20,18,13,0]),([w1,w0,w2,w3,w4,w136,w88,w5],[72,28,2,1,9,14,29,8,3,12,73,15,17,13,56,0]),([w8,w1,w0,w382,w2,w3,w4,w5],[81,77,5,22,12,2,7,6,3,27,13,83,11,10,18,33])]
noncomputable def stop_G7x10:=[([w1,w0,w2,w3,w4,w106,w5],[78,92,142,23,24,5,34,1,6,8,0,4,50,72,75,77,9]),([w8,w9,w1,w0,w2,w3,w4,w5],[72,3,26,28,2,76,5,47,12,18,22,14,24,4,81,32,49]),([w35,w9,w1,w0,w2,w3,w4,w5],[79,39,2,20,72,12,47,83,24,3,18,5,17,4,25,22,14,32]),([w102,w1,w0,w3,w4,w38,w5],[73,76,5,4,25,49,1,9,34,29,20,2,6,18,14,27,21,80,74,17,0]),([w90,w1,w0,w2,w3,w4,w38,w5],[74,1,8,5,6,24,20,25,80,83,0,4,78,18,29,50,28,40,33,17]),([w1,w0,w2,w3,w4,w439,w5],[79,159,78,17,25,13,27,72,12,18,1,0,26,2,5,8,61,9]),([w8,w103,w1,w0,w2,w3,w4,w5],[73,72,5,13,22,79,26,81,27,12,3,25,6,2,18,7]),([w1,w0,w2,w3,w4,w204,w5],[74,78,162,20,5,27,34,6,18,1,8,29,7,0,40,72])]
noncomputable def stop_G7x11:=[([w1,w0,w2,w3,w21,w4,w5,w91],[2,1,5,9,24,26,23,8,29,55,45,74,77,39,58,6,31,14,25,22,36,12,28]),([w1,w0,w2,w3,w4,w38,w5,w34],[72,73,5,2,0,22,20,1,27,83,50,109,82,8,78,42,25,28]),([w103,w1,w0,w3,w4,w5,w99],[79,73,5,25,17,4,12,9,27,18,40,14,1,26,13,6,2,7,74,20,0]),([w1,w0,w100,w3,w4,w5,w99],[77,74,76,4,3,7,17,18,25,27,14,9,1,0,2,40,46,20]),([w1,w0,w2,w3,w4,w88,w5,w99],[73,72,29,38,28,9,14,2,1,39,12,3,17,8,47,4,7,0]),([w35,w1,w0,w2,w22,w3,w4],[74,183,9,3,42,28,20,1,12,6,11,80,72,8,14,73,0,5,4,30,7,23]),([w8,w35,w1,w0,w2,w3,w4],[73,189,4,5,2,12,0,28,1,8,14,20,82,75,72,18,23,33,7,6])]
noncomputable def stop_G7x12:=[([w92,w0,w2,w3,w4,w5],[78,85,23,140,26,4,38,72,0,22,5,28,1,9,12]),([w1,w0,w2,w104,w3,w4,w5],[153,90,20,28,5,1,4,6,8,26,79,14,29,25,0,75,77,72]),([w1,w0,w2,w412,w3,w4,w5],[72,79,19,18,28,20,27,14,5,2,3,22,6,12,25,58]),([w1,w0,w2,w134,w3,w4,w5],[163,76,17,13,23,9,1,7,5,25,77,0,14,79,75,38,12,46]),([w1,w0,w2,w3,w418,w4,w5],[72,166,9,34,7,73,2,5,1,24,6,14,4,12,20,8,75,0]),([w1,w0,w2,w417,w3,w4,w5],[74,191,13,5,4,6,10,1,7,17,8,14,25,58,77,79,72]),([w1,w0,w2,w132,w3,w4,w5],[73,195,13,4,5,26,2,10,1,8,14,12,18,75,0,6,79,72,7])]
noncomputable def stop_G7x13:=[([w1,w0,w7,w3,w21,w4,w5],[72,133,76,26,34,1,9,4,5,12,0,63,14,23,2,8,38,51,31]),([w1,w0,w7,w3,w4,w38,w5],[134,76,90,78,23,52,5,34,1,29,0,49,2,27,14,8,9,73,72]),([w89,w1,w0,w7,w3,w4,w5],[135,76,78,26,23,52,3,28,12,5,0,14,4,1,45,51,2,8,9,72,77]),([w1,w0,w2,w3,w199,w4,w5],[74,138,76,9,26,22,1,72,29,75,3,5,25,77,34,0]),([w1,w94,w2,w3,w4,w5],[78,85,76,26,141,24,72,28,0,22,12,1,5,4,23]),([w1,w0,w2,w3,w193,w4,w5],[74,144,78,3,26,9,2,75,72,24,1,77,28,5,8,4,76,42,0]),([w10,w9,w1,w0,w3,w4,w5],[72,145,76,28,1,26,5,0,14,12,9,64,23,49,25,21,32]),([w1,w0,w2,w3,w419,w4,w5],[72,79,157,26,9,1,34,5,78,12,2,18,8,14,4,58,75,77]),([w1,w0,w93,w2,w4,w5],[101,74,29,81,23,79,1,5,31,4,2,8,7,0,18,24,13,75,6])]
noncomputable def stop_G7x14:=[([w10,w1,w0,w2,w22,w3,w4,w5],[3,2,26,34,1,9,4,6,52,29,0,93,50,28,5,14,24,25,21,81,23,60,12]),([w8,w10,w1,w0,w2,w3,w4,w5],[72,50,28,3,2,5,8,12,107,0,9,1,6,4,25,18,81,32]),([w35,w10,w1,w0,w2,w3,w4,w5],[5,6,1,9,25,73,4,2,0,75,12,23,72,26,28,106,14,18,52,32,59,43]),([w6,w35,w1,w0,w2,w3,w5],[179,9,20,73,65,4,5,7,12,6,0,72,2,1,11,80,3,83,8,14,23,43,37]),([w90,w1,w0,w2,w22,w3,w4],[72,74,112,19,3,14,2,8,1,4,17,30,40,33]),([w37,w1,w0,w2,w3,w5],[88,72,73,4,7,6,11,5,8,0,12,1,14,23,18,82])]
noncomputable def stop_G7x15:=[([w1,w0,w2,w3,w4,w5,w206],[73,131,78,29,5,38,23,9,76,12,1,14,2,39,8,26,72,0]),([w1,w0,w7,w2,w3,w4,w5,w91],[2,1,5,26,57,8,29,81,23,25,76,39,6,38,4,24,77,74,31,14,36,12,28,0]),([w6,w1,w0,w2,w3,w4,w5,w99],[73,5,38,6,39,47,13,7,0,14,9,2,17,1,26,46,4,23,80,20]),([w90,w1,w0,w2,w3,w4,w5,w99],[3,2,17,9,7,1,8,23,14,39,47,25,12,24,18,13,40,4,33,20,0]),([w1,w0,w2,w3,w4,w5,w456],[73,72,172,2,5,11,23,85,8,18,17,1,4,78,76,25,36,13,0]),([w6,w1,w0,w2,w3,w4,w5,w34],[73,72,5,6,0,4,20,82,3,9,74,1,87,14,2,8,42,13]),([w1,w97,w2,w3,w4,w5,w34],[72,73,91,9,20,0,2,5,4,77,1,85,6,31,32,76,37,30,15,36,13]),([w1,w0,w96,w3,w4,w5,w34],[72,73,114,2,5,4,0,20,8,77,1,6,31,32,76,37,30,11,36,16]),([w95,w1,w0,w3,w4,w5,w34],[72,73,115,2,4,5,7,0,8,14,6,1,78,76,30,21,36,20,13]),([w1,w0,w2,w3,w117,w5,w34],[73,72,186,2,0,5,4,77,8,6,1,31,32,37,30,54,36,10,16])]
noncomputable def stop_G7x16:=[([w9,w1,w0,w2,w3,w4,w5,w91],[79,39,2,20,26,72,47,17,18,3,14,58,4,25,22,6,32,49,12]),([w102,w1,w0,w2,w22,w3,w4,w5],[74,3,2,7,24,25,9,17,5,6,1,34,0,13,14,18,20,60,12]),([w8,w89,w1,w0,w2,w3,w4,w5],[77,5,12,2,4,1,6,18,72,8,0,17,7,25,13,33]),([w8,w1,w0,w2,w22,w3,w4,w5],[77,75,3,9,17,2,4,5,6,7,12,72,1,14,8]),([w87,w0,w2,w3,w4,w5,w34],[72,73,91,19,2,9,0,4,22,7,20,3,85,31,30,15,36,16]),([w8,w1,w0,w2,w181,w3,w4,w5],[77,5,12,27,2,1,6,18,72,8,7,17,13,0,24,81,33])]
noncomputable def stop_G7x17:=[([w1,w0,w7,w2,w4,w5,w34],[72,136,29,23,3,52,84,5,6,8,12,0,31,38,81,22,4,75,24,76]),([w8,w10,w1,w0,w2,w4,w5],[81,147,50,3,28,12,5,2,32,6,4,22,0,72,38,25,24,31,75]),([w8,w1,w0,w2,w4,w88,w5],[73,170,4,5,2,56,34,1,8,14,24,72,74,12,81,18,29,13,7,33,0]),([w6,w1,w0,w2,w4,w5,w34],[73,177,20,22,9,15,4,72,5,80,6,2,7,24,0,3,8,42,67,13]),([w8,w1,w0,w2,w22,w4,w5],[77,74,180,5,15,9,17,75,2,4,3,24,30,1,8,18,81,7,33]),([w90,w1,w0,w2,w4,w5,w34],[72,74,185,19,15,3,22,2,75,8,4,31,30,40,21,33])]
noncomputable def stop_G7x18:=[([w1,w0,w2,w3,w4,w136,w5],[74,171,9,17,2,72,3,24,75,1,11,13,8,14,29,73,79,80,30,0]),([w1,w0,w2,w3,w4,w201,w5],[74,190,24,72,23,1,4,5,6,80,14,8,11,7,79,33,0])]
noncomputable def stop_G7x19:=[([w153,w1,w0,w2,w3,w4,w5],[74,132,78,26,3,8,75,27,14,1,72,76,2,22,5,24,23,33,0]),([w1,w0,w2,w22,w3,w21,w4,w5],[2,1,26,5,8,29,28,9,4,3,6,24,34,51,14,22,23,25,42,12,0]),([w8,w1,w0,w2,w3,w21,w4,w5],[3,2,26,12,9,4,5,1,6,8,28,22,34,24,23,31,14,81,33,0]),([w130,w1,w0,w2,w3,w4,w5],[137,76,95,34,1,24,5,9,23,28,26,3,72,22,75,77,0,4,31]),([w35,w1,w0,w2,w3,w21,w4,w5],[5,1,6,8,4,24,9,22,73,75,12,26,28,31,14,25,23,43,0]),([w6,w9,w1,w0,w2,w3,w4,w5],[72,79,5,2,20,47,3,26,24,14,0,4,38,1,8,21,49,28]),([w1,w0,w2,w22,w3,w4,w38,w5],[74,2,3,24,1,29,25,8,28,83,34,50,0,5,27,6,78,18,20,42,17]),([w8,w1,w0,w2,w3,w4,w38,w5],[73,5,27,2,6,0,29,22,1,28,25,80,83,20,8,50,33,17,34]),([w6,w1,w0,w100,w2,w3,w4,w5],[74,3,2,4,1,26,8,0,20,7,45,24,34,5,17,9,13,51,46]),([w1,w0,w2,w22,w3,w432,w4,w5],[75,2,3,17,9,1,7,8,11,24,72,28,26,18,30]),([w87,w0,w2,w3,w4,w5],[85,72,73,4,7,15,18,13,2,5,14,0,1,6,12,8,20])]
noncomputable def stop_G7x20:=[([w1,w0,w2,w22,w3,w4,w34],[72,113,9,17,7,2,73,13,20,0,5,30,4,6,60,3,16,11]),([w1,w0,w2,w22,w3,w4,w91],[74,182,9,42,3,17,2,7,1,11,8,14,16,77,20,23,13,80,72,12]),([w8,w1,w0,w2,w3,w4,w34],[72,73,184,2,23,5,22,13,9,6,4,77,30,36,16,31,37,33,0]),([w37,w1,w0,w2,w3,w5,w34],[73,72,88,19,6,0,9,5,8,4,10,36,80,1,31,18,30,11]),([w8,w1,w0,w2,w3,w4,w91],[73,188,20,9,13,17,3,7,14,2,1,8,23,74,16,80,18,0,72,33,12]),([w35,w1,w0,w2,w3,w5,w91],[74,193,77,9,2,3,18,11,1,8,7,17,80,14])]
noncomputable def stop_G7x21:=[([w1,w0,w2,w3,w4,w118,w5],[74,155,76,1,7,18,45,75,3,0,34,29,5,25,4,9,72]),([w1,w0,w2,w3,w4,w202,w5],[79,111,74,20,1,4,17,24,3,8,13,0,2,25,26,72,7]),([w1,w97,w2,w3,w4,w5],[85,79,72,14,7,4,15,2,73,5,12,1,8,6,13,20,0])]
noncomputable def stop_G7x22:=[([w6,w1,w0,w7,w2,w3,w4,w5],[72,5,28,6,8,3,76,23,0,38,14,80,52,1,4,24,51,49,26]),([w231,w1,w0,w2,w3,w4,w5],[72,164,13,7,73,2,4,5,14,1,8,6,12,38,20,75,0]),([w1,w0,w2,w3,w105,w5],[110,78,73,65,17,20,53,5,34,7,2,1,6,14,72,12,0,8]),([w1,w0,w93,w2,w3,w4,w5],[101,72,14,79,7,4,2,13,1,5,29,23,8,75,0,81,6,77]),([w89,w1,w0,w2,w3,w4,w88,w5],[72,79,1,29,2,8,13,17,78,23,0,9,24,51,21,7]),([w6,w1,w0,w2,w3,w88,w5],[72,168,13,9,17,6,1,0,12,4,80,24,19,5,2,3,51,49]),([w1,w0,w2,w22,w3,w4,w88,w5],[72,28,2,1,9,14,29,8,3,73,12,17,13,24,54,7]),([w8,w1,w0,w2,w3,w4,w88,w5],[73,72,5,4,2,17,12,1,14,8,13,74,6,7,0]),([w138,w1,w0,w2,w3,w4,w88,w5],[73,72,5,15,4,17,2,12,1,14,6,8,74,7,13]),([w120,w6,w1,w0,w2,w3,w4,w5],[72,3,13,6,0,5,4,2,79,11,7,15,9,27,21,20]),([w119,w6,w1,w0,w2,w3,w4,w5],[79,39,2,20,11,47,0,5,72,6,4,3,9,90,13,15,49,7]),([w129,w6,w1,w0,w2,w3,w4,w5],[74,3,2,9,4,1,6,13,15,20,73,5,0,80,12,11,21]),([w129,w1,w0,w2,w3,w4,w5],[74,175,9,3,2,19,12,1,14,8,13,20,73,11,24,79,72,17,80]),([w6,w1,w0,w2,w3,w4,w36],[94,82,35,20,5,4,6,0,24,1,2,11,3,80,8,14,7,13,17,26]),([w1,w0,w2,w3,w4,w36],[94,82,20,4,5,0,1,14,6,8,11,17,30,73,13,7]),([w128,w6,w1,w0,w2,w3,w4,w5],[73,45,5,2,15,39,6,4,13,74,55,20,0,82,17,11,21]),([w128,w1,w0,w2,w3,w4,w5],[73,176,45,17,20,3,2,11,1,8,14,13,74,19,18,39,55,79,72,12,82]),([w6,w1,w0,w2,w3,w4,w23],[87,80,35,14,5,6,0,20,1,8,11,7,3,2,82,24,26,13,36]),([w1,w0,w2,w3,w4,w23],[87,80,20,4,5,0,1,14,6,8,36,11,33,74,7,13]),([w6,w90,w1,w0,w2,w3,w4,w5],[72,74,8,1,14,7,9,3,6,73,20,0,5,2,13,80]),([w1,w0,w96,w3,w4,w5],[114,78,73,7,5,16,2,12,4,11,6,1,8,14,72,20,0]),([w95,w1,w0,w3,w4,w5],[115,76,73,13,12,7,9,1,5,21,20,4,72,14,0]),([w232,w1,w0,w2,w3,w4,w5],[72,74,192,19,8,14,3,1,80,2,11,16,69,25,33,10])]
noncomputable def stop_G7x23:=[([w8,w90,w1,w0,w2,w3,w4],[72,116,9,7,20,74,6,5,1,0,4,12,28,2,33,16,18,48])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BL []))) (BL stop_G7x5)) (BN (BN (BN (BL stop_G7x6) (BN (BL []) (BL stop_G7x7))) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10))) (BL stop_G7x11))) (BN (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BL stop_G7x16))) (BN (BL stop_G7x17) (BN (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BL stop_G7x20)) (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4)) levelEmpty)) (LL stop_B stop_W stop_I6 stop_C7x5)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LN levelEmpty (LL stop_B stop_W stop_I6 stop_C7x7))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LL stop_B stop_W stop_I6 stop_C7x10))) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)) (LL stop_B stop_W stop_I6 stop_C7x16))) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)) (LL stop_B stop_W stop_I6 stop_C7x23))))))
noncomputable def stop_G8x0:=[([w1,w0,w2,w3,w21,w4,w5],[76,121,34,26,1,72,0,22,27,24,95,5,12,78,23,6,8,63,14,9]),([w10,w1,w0,w2,w3,w4,w5],[78,122,50,28,0,92,5,38,72,27,1,6,23,12,76,8,14,9,64]),([w1,w0,w2,w3,w4,w38,w5],[76,123,86,0,1,38,34,5,27,23,50,62,22,8,6,29,26]),([w102,w1,w0,w2,w3,w4,w5],[78,127,73,24,29,5,34,0,57,2,1,6,9,26,86,76,72,12,27,8,14,35]),([w89,w1,w0,w2,w3,w4,w5],[76,128,74,26,0,1,28,23,27,5,29,75,78,24,22,2,8,9,96,63,35]),([w1,w0,w2,w3,w4,w88,w5],[129,86,72,27,0,28,14,6,1,5,38,8,23,24,29,78,76,26,12]),([w1,w0,w2,w22,w3,w4,w5],[93,74,0,9,26,29,3,34,38,2,1,27,5,8,14,12,78,76,24,28,97,96,98,6,60]),([w8,w1,w0,w2,w3,w4,w5],[97,73,0,27,26,12,5,2,14,1,34,6,22,91,78,76,93,82,8,29,28,48]),([w35,w1,w0,w2,w3,w4,w5],[106,86,75,73,27,0,24,57,5,1,14,2,22,6,78,76,8,38,12,23,99])]
noncomputable def stop_G8x1:=[([w1,w0,w7,w2,w3,w4,w5],[78,120,29,23,0,90,5,38,6,1,8,34,72,14,50,103,12,27,63]),([w9,w1,w0,w2,w3,w4,w5],[76,103,12,57,104,0,39,26,24,1,14,72,28,6,47,78,5,22,9,64]),([w103,w1,w0,w2,w3,w4,w5],[78,124,86,22,28,0,70,72,6,24,27,1,26,8,12,55,76,5]),([w1,w0,w100,w2,w3,w4,w5],[78,125,74,22,29,3,34,0,57,27,6,5,26,2,76,72,24,75,1,8,9,104,40]),([w1,w0,w2,w3,w4,w5,w99],[76,126,73,38,12,39,0,26,28,23,9,1,5,78,47,2,14,40,27,96]),([w6,w1,w0,w2,w3,w4,w5],[105,86,0,27,23,5,38,6,9,1,34,2,14,3,78,76,8,24,50,29,26]),([w1,w0,w2,w3,w4,w5,w34],[91,72,0,73,27,29,2,5,23,22,14,1,82,26,12,8,6,78,76,98,97,60,86]),([w90,w1,w0,w2,w3,w4,w5],[98,74,72,9,26,0,1,38,23,5,14,29,8,6,80,27,12,91,78,76,93,24,48]),([w1,w0,w2,w3,w4,w5,w91],[99,86,74,77,38,0,9,57,5,2,1,58,26,29,23,8,14,78,45,76,39,55,22,12])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BL stop_G8x1))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1))
noncomputable def stop_G9x0:=[([w1,w0,w2,w3,w4,w5],[119,0,45,22,50,57,86,12,5,38,1,14,6,8,27,23,34])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)
def target (x : Fin 6 → Bool) : Bool := (30765370841856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 567520922252483806947931576081152
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨8, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨10, by omega⟩ ⟨11, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨11, by omega⟩ ⟨15, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨8, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨10, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨11, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨15, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 9]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_130916__k12

theorem PEqualNP.Outside.V_meta_130916__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30765370841856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30765370841856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130916__k12.Main.upper, PEqualNP.Outside.V_meta_130916__k12.LB.lower⟩
