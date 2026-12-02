import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130920__k12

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
def w0:=0xffff0000ffff0000ffff0000ffff0000
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xffffffff00000000ffffffff00000000
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xcccccccccccccccccccccccccccccccc
def w6:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w7:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w8:=0xff000000ff000000ff000000ff000000
def w9:=0xffff000000000000ffff0000
def w10:=0xf0f0f0f000000000f0f0f0f000000000
def w11:=0xf000f000f000f000f000f000f000f000
def w12:=0xffffccccffffccccffffccccffffcccc
def w13:=0xf0f00000f0f00000f0f00000f0f00000
def w14:=0xf0f0000ffff00000f0f0000ffff0000
def w15:=0xffffffffffff0000ffffffffffff0000
def w16:=0xf0f00000f0f00000f0f00000f0f0
def w17:=0xf0000000f0000000f0000000f0000000
def w18:=0xffff000000000000ffff000000000000
def w19:=0xffffffffffffaaaaffffffffffffaaaa
def w20:=0xf0f00000ffff0000f0f00000ffff0000
def w21:=0xf0f00000f0f00000f0f00000f0f0000
def w22:=0xf0f00000f5f50000f0f00000f5f50000
def w23:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w24:=0xf0f0f0f000000000f0f0f0f00000000
def w25:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w26:=0xff00000000000000ff00000000000000
def w27:=0xfcfcfcfc00000000fcfcfcfc
def w28:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w29:=0xff00ff00ff000000ff00ff00ff000000
def w30:=0xf0f0f0f000000000f0f0f0f0
def w31:=0xf0000000f0000000f0000000f000000
def w32:=0xf0fffff0a0aaaaa0f0fffff0a0aaaaa
def w33:=0xf0000000ff000000f0000000ff000000
def w34:=0xf0f0f0f00000f0f0f0f0f0f00000f0f0
def w35:=0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w36:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w37:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w38:=0x555500000000000055550000
def w39:=0xf0f0000000000000f0f0000000000000
def w40:=0xff00ff0003000300ff00ff0003000300
def w41:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w42:=0xff00000000000000ff000000
def w43:=0xfcfc0000fcfc0000fcfc0000fcfc
def w44:=0xf000f000f500f500f000f000f500f500
def w45:=0xaaaa0000aaaa0000aaaa0000aaaa
def w46:=0xffff0000aaaa0000ffff0000aaaa
def w47:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w48:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w49:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w50:=0xf0000000f5000000f0000000f5000000
def w51:=0xff00ff000f000f00ff00ff000f000f00
def w52:=0xf000f000ff00ff00f000f000ff00ff00
def w53:=0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0
def w54:=0xf0f0ffff00000000f0f0ffff00000000
def w55:=0xfafafafafafafafafafafafafafafafa
def w56:=0xfefeaaaafefeaaaafefeaaaafefeaaaa
def w57:=0xfffff0f0ffff0000fffff0f0ffff0000
def w58:=0xc0c0c0cfcfcfcfc0c0c0c0cfcfcfcfc
def w59:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w60:=0xfcfcfcfcfcfca8a8fcfcfcfcfcfca8a8
def w61:=0xff000300ff000300ff000300ff000300
def w62:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w63:=0xf0f0f0fffff00000f0f0f0fffff0000
def w64:=0xf0fffff000000000f0fffff00000000
def w65:=0xf0000000f5005500f0000000f5005500
def w66:=0xfcccccccfcccccccfcccccccfccccccc
def w67:=0xff0000000f000000ff0000000f000000
def w68:=0xff000000ff005500ff000000ff005500
def w69:=0xffff0000aaaa0000ffff0000aaaa0000
def w70:=0xffffffffff000000ffffffffff000000
def w71:=0xffffff0000000000ffffff00000000
def w72:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w73:=0xff000f00ff000f00ff000f00ff000f00
def w74:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w75:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w76:=0xf0ffffff00000000f0ffffff00000000
def w77:=0xfcfcfcfc00000000fcfcfcfc00000000
def w78:=0xffffffffff000000ffffffffff0000
def w79:=0xf0f0f0fffff0a0a0f0f0f0fffff0a0a
def w80:=0xecececececececececececececececec
def w81:=0xf300f30003000300f300f30003000300
def w82:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w83:=0xff005500ff005500ff005500ff005500
def w84:=0xff00f000ff000000ff00f000ff000000
def w85:=0xff00f000ff00f000ff00f000ff00f000
def w86:=0xf5f5000000000000f5f50000
def w87:=0xfcfc000000000000fcfc0000
def w88:=0xa0a00000a0a00000a0a00000a0a0
def w89:=0xff000000ff000000ff000000ff00
def w90:=0xffff000000000000ffff00000000
def w91:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w92:=0x3030000ffff000003030000ffff0000
def w93:=0xc0c0000fcfc00000c0c0000fcfc0000
def w94:=0xf000000ff0000000f000000ff000000
def w95:=0xf000000ffff00000f000000ffff0000
def w96:=0xf00ff000f00ff000f00ff000f00ff00
def w97:=0xf0f00005f5f00000f0f00005f5f0000
def w98:=0xf0f0f0fffffaaaa0f0f0f0fffffaaaa
def w99:=0xfff00000fff00000fff00000fff0000
def w100:=0xfff0000ffff00000fff0000ffff0000
def w101:=0xfffffff000000000fffffff00000000
def w102:=0xfffffff0aaaaaaa0fffffff0aaaaaaa
def w103:=0x3030f0f03030f0f03030f0f03030f0f0
def w104:=0x5050f0f05050f0f05050f0f05050f0f0
def w105:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w106:=0xaaffffffaaaaaaaaaaffffffaaaaaaaa
def w107:=0xcccc0000cccc0000cccc0000cccc0000
def w108:=0xeeeecccceeeecccceeeecccceeeecccc
def w109:=0xf000000000000000f000000000000000
def w110:=0xf000f000ff00f000f000f000ff00f000
def w111:=0xf0f0f0f000f0f0f0f0f0f0f000f0f0f0
def w112:=0xf0f0f0f055550000f0f0f0f055550000
def w113:=0xf0f0f0f0ffff0000f0f0f0f0ffff0000
def w114:=0xf0f0fcfc0000fcfcf0f0fcfc0000fcfc
def w115:=0xf500f500f500f500f500f500f500f500
def w116:=0xfcfcfcfc0000fcfcfcfcfcfc0000fcfc
def w117:=0xfcfcfcfcccccfcfcfcfcfcfcccccfcfc
def w118:=0xfcfcfcfcececececfcfcfcfcecececec
def w119:=0xfefefefeaaaaaaaafefefefeaaaaaaaa
def w120:=0xff000000ff00ff00ff000000ff00ff00
def w121:=0xff00ff00ff00aa00ff00ff00ff00aa00
def w122:=0xffff00000f0f0000ffff00000f0f0000
def w123:=0xffff0a0affff0a0affff0a0affff0a0a
def w124:=0xffffffff0000fcfcffffffff0000fcfc
def w125:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w126:=0xfffffffffcfc0000fffffffffcfc0000
def w127:=0xfffffffffefeaaaafffffffffefeaaaa
def w128:=0x3030000030300000303000003030
def w129:=0xf0000000f0000000f0000000f000
def w130:=0xf000f000f000f000f000f000f000f0
def w131:=0xff0000ffff000000ff0000ffff0000
def w132:=0xc0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc
def w133:=0xc0cfcfcfcfcfcfc0c0cfcfcfcfcfcfc
def w134:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w135:=0xf0000000ff00ff00f0000000ff00ff00
def w136:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w137:=0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
def w138:=0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w139:=0xffccffccffccffccffccffccffccffcc
def w140:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w141:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w142:=0x545454540000000054545454
def w143:=0xf0f0000000000000f0f00000
def w144:=0xfefeaaaa00000000fefeaaaa
def w145:=0xfffff0f000000000fffff0f0
def w146:=0xecec0000ecec0000ecec0000ecec
def w147:=0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w148:=0xfcfcfcfcfcfc0000fcfcfcfcfcfc
def w149:=0xffffffffaaaa0000ffffffffaaaa
def w150:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w151:=0xf0a0f000f0a0f000f0a0f000f0a0f0
def w152:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f0
def w153:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w154:=0xff0000f0ff000000ff0000f0ff0000
def w155:=0xff0000fcff000000ff0000fcff0000
def w156:=0xffffffaaaaaaaa00ffffffaaaaaaaa
def w157:=0x303ffff0202aaaa0303ffff0202aaaa
def w158:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w159:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w160:=0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w161:=0xc0c0c0cfcfc0c0c0c0c0c0cfcfc0c0c
def w162:=0xcfcfcfcfcfcfcfc0cfcfcfcfcfcfcfc
def w163:=0xe0e0a0afefeaaaa0e0e0a0afefeaaaa
def w164:=0xf000f000f0000000f000f000f000000
def w165:=0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a
def w166:=0xf0fffffaaaaaaaa0f0fffffaaaaaaaa
def w167:=0xf0fffffffffaaaa0f0fffffffffaaaa
def w168:=0xfffffff0f0000000fffffff0f000000
def w169:=0xfffffff0fff00000fffffff0fff0000
def w170:=0x3f3f00003f3f00003f3f00003f3f0000
def w171:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w172:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w173:=0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
def w174:=0xaaaaaaaafefeaaaaaaaaaaaafefeaaaa
def w175:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w176:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w177:=0xc000c000c000c000c000c000c000c000
def w178:=0xc000ff00c000ff00c000ff00c000ff00
def w179:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w180:=0xccccececccccececccccececccccecec
def w181:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w182:=0xccfcfcfcccfcfcfcccfcfcfcccfcfcfc
def w183:=0xcfffcccccfffcccccfffcccccfffcccc
def w184:=0xeeeeececeeeeececeeeeececeeeeecec
def w185:=0xf000000055005500f000000055005500
def w186:=0xf0000000f0f0f0f0f0000000f0f0f0f0
def w187:=0xf0005000f0005000f0005000f0005000
def w188:=0xf000f00000000000f000f00000000000
def w189:=0xf000f00055000000f000f00055000000
def w190:=0xf000f000f0000000f000f000f0000000
def w191:=0xf000f000ff000000f000f000ff000000
def w192:=0xf000f300f000f300f000f300f000f300
def w193:=0xf000f500f500f500f000f500f500f500
def w194:=0xf0f00000f0f0f0f0f0f00000f0f0f0f0
def w195:=0xf0f05050f0f05050f0f05050f0f05050
def w196:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w197:=0xf0f0f0f0f0000000f0f0f0f0f0000000
def w198:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w199:=0xf0f0ffffa0a0aaaaf0f0ffffa0a0aaaa
def w200:=0xf300030003000300f300030003000300
def w201:=0xf3000300f3000300f3000300f3000300
def w202:=0xf300f3000300f300f300f3000300f300
def w203:=0xf300ff000300ff00f300ff000300ff00
def w204:=0xf5005500f5005500f5005500f5005500
def w205:=0xfafac8c8fafac8c8fafac8c8fafac8c8
def w206:=0xfcfcfcfcfcfc0000fcfcfcfcfcfc0000
def w207:=0xfefefefefefeaaaafefefefefefeaaaa
def w208:=0xff00000003000000ff00000003000000
def w209:=0xff000000fff0f0f0ff000000fff0f0f0
def w210:=0xff00030003000300ff00030003000300
def w211:=0xff000f000f000f00ff000f000f000f00
def w212:=0xff005f00ff005f00ff005f00ff005f00
def w213:=0xff00ff000300ff00ff00ff000300ff00
def w214:=0xff00ff000f000000ff00ff000f000000
def w215:=0xff00ff000f00ff00ff00ff000f00ff00
def w216:=0xff00ff00ab00ab00ff00ff00ab00ab00
def w217:=0xff0f0f0fff000000ff0f0f0fff000000
def w218:=0xffff000003030000ffff000003030000
def w219:=0xffff0f0f00000000ffff0f0f00000000
def w220:=0xffff0f0fffff0000ffff0f0fffff0000
def w221:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w222:=0xffffececffffececffffececffffecec
def w223:=0xfffff000fffff000fffff000fffff000
def w224:=0xfffff0f000000000fffff0f000000000
def w225:=0xffffff00ffffff00ffffff00ffffff00
def w226:=0xffffffff0000f0f0ffffffff0000f0f0
def w227:=0xffffffff0f0f0000ffffffff0f0f0000
def w228:=0x505050500000000050505050
def w229:=0xfafaaaaa00000000fafaaaaa
def w230:=0x2222000022220000222200002222
def w231:=0xcccc0000cccc0000cccc0000cccc
def w232:=0xffffffff00000000ffffffff0000
def w233:=0xf0f0f0fff0f0f000f0f0f0fff0f0f0
def w234:=0xff000000ff000000ff000000ff0000
def w235:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w236:=0xcfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc
def w237:=0xf000f000f000f000f000f000f000f00
def w238:=0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a
def w239:=0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
def w240:=0xf0ffcfc0f0ffcfc0f0ffcfc0f0ffcfc
def w241:=0xffff0f00ffff0f00ffff0f00ffff0f0
def w242:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w243:=0x33333333333322223333333333332222
def w244:=0x55554444555544445555444455554444
def w245:=0x5f5f4c4c5f5f4c4c5f5f4c4c5f5f4c4c
def w246:=0xa000a000a000a000a000a000a000a000
def w247:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w248:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w249:=0xaaaaaaaafafaaaaaaaaaaaaafafaaaaa
def w250:=0xafafffffaaaaaaaaafafffffaaaaaaaa
def w251:=0xccccccccdcdcdcdcccccccccdcdcdcdc
def w252:=0xccffccccccffccccccffccccccffcccc
def w253:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w254:=0xeccceccceccceccceccceccceccceccc
def w255:=0xf000faaaf000faaaf000faaaf000faaa
def w256:=0xf000ff00f000ff00f000ff00f000ff00
def w257:=0xf0f00000fcfcfcfcf0f00000fcfcfcfc
def w258:=0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
def w259:=0xfafaaaaaaaaaaaaafafaaaaaaaaaaaaa
def w260:=0xfafafafafafaaaaafafafafafafaaaaa
def w261:=0xfafaffffaaaaaaaafafaffffaaaaaaaa
def w262:=0xfc000000fc000000fc000000fc000000
def w263:=0xfcccfcccfcccccccfcccfcccfccccccc
def w264:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w265:=0xfcfc0000fcfcfcfcfcfc0000fcfcfcfc
def w266:=0xfeaaaaaafeaaaaaafeaaaaaafeaaaaaa
def w267:=0xff000000f0000000ff000000f0000000
def w268:=0xff000000fffcfcfcff000000fffcfcfc
def w269:=0xff003300ff003300ff003300ff003300
def w270:=0xff00dd00ff00dd00ff00dd00ff00dd00
def w271:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w272:=0xff00ff00af00af00ff00ff00af00af00
def w273:=0xff0f0f0f00000000ff0f0f0f00000000
def w274:=0xffccccccffccccccffccccccffcccccc
def w275:=0xfff0f0f000000000fff0f0f000000000
def w276:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w277:=0xffff0000f0f00000ffff0000f0f00000
def w278:=0xffff0f0fffff0a0affff0f0fffff0a0a
def w279:=0xffffaaaafafaaaaaffffaaaafafaaaaa
def w280:=0xffffafafaaaaaaaaffffafafaaaaaaaa
def w281:=0xfffffafaaaaaaaaafffffafaaaaaaaaa
def w282:=0xfffffffff0f00000fffffffff0f00000
def w283:=0xfffffffffafaaaaafffffffffafaaaaa
def w284:=0xfffffffffafafafafffffffffafafafa
def s1_T : Nat := 0xaac8aac8aac8aac8aac8aac8aac8aac8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (6,4)) (RL (6,2))) (RN (RL (3,2)) (RL (9,1)))) (RN (RN (RL (3,1)) (RL (6,14))) (RL (9,12)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w3,w5,w1,w4],[1,3,5,6,7,2,4])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 5 (rfl)
def s2_T : Nat := 0xaba0aba0aba0aba0aba0aba0aba0aba
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,10,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,6))) (RL (1,8))) (RN (RL (3,6)) (RL (9,15)))) (RN (RN (RN (RL (1,2)) (RL (1,13))) (RL (4,12))) (RN (RL (4,0)) (RL (7,13))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w3,w5,w1,w4],[1,4,6,9,2,3,5,7,8,10])]
noncomputable def s2_D3:=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 5 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,5,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (3,0))) (RN (RL (2,1)) (RL (2,6)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w3,w5,w1],[1,4,5,2,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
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
noncomputable def s4_G2x0:=[([w3,w5,w1],[1,3,5,2,4,6])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x66666666666666666666666666666666
def s5_R : List Nat := [0,1]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (2,0)) (RL (1,3))) (RN (RL (1,0)) (RL (2,3)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w3,w5],[1,3,2,4])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 (rfl)
def s6_T : Nat := 0x2efe2efe2efe2efe2efe2efe2efe2efe
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2]),(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s6_t : Tabs := (2,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,0)) (RL (13,12))) (RN (RL (1,0)) (RL (4,12)))) (RN (RN (RL (10,14)) (RL (4,0))) (RN (RL (13,15)) (RL (6,14))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w5,w37,w1,w4],[6,2,7,8,1]),([w3,w5,w11,w1],[5,4,1,3,2])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w3,w5,w1,w4],[9,10,1,4,3,6,5,2,7,0,8])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xab80ab80ab80ab80ab80ab80ab80ab8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1]),(0x22222222222222222222222222222222,3,[2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s3_B s3_L rfl,mkSlice (w:=1) s7_B s5_B s5_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s7_t : Tabs := (2,12,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (7,6)) (RL (7,13))) (RL (9,13))) (RN (RN (RL (4,6)) (RL (4,8))) (RL (9,1)))) (RN (RN (RN (RL (9,8)) (RL (3,2))) (RL (4,0))) (RN (RN (RL (3,1)) (RL (3,15))) (RL (4,12))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w248,w1,w4,w139],[6,5,1,2,4,8]),([w130,w3,w1,w139],[2,3,7,1,6])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w3,w1,w4,w139],[13,14,6,5,2,3,4,0,1,9]),([w3,w5,w1,w4,w276],[2,3,1,4,10,8,5,9,11,6,7]),([w130,w3,w5,w1,w4],[2,1,4,3,7,6,8,5,12,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w3,w5,w1,w4],[13,3,8,14,4,7,2,0,1,5,9])]
noncomputable def s7_D5:=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s8_B s4_B s4_L rfl,mkSlice (w:=5) s8_B s5_B s5_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s8_t : Tabs := (2,13,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (11,15)) (RL (13,15))) (RN (RL (6,14)) (RL (11,1)))) (RN (RN (RL (6,2)) (RL (6,0))) (RL (11,10)))) (RN (RN (RN (RL (3,2)) (RL (9,12))) (RL (3,1))) (RN (RN (RL (9,1)) (RL (6,12))) (RL (9,8))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w242,w72,w5,w4],[5,4,10,7,1,11]),([w150,w3,w72,w4],[7,3,1,2,5])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w3,w72,w5,w4],[14,15,3,4,5,10,1,0,2,6]),([w3,w179,w5,w1,w4],[2,1,3,7,6,8,9,5,11,12,4]),([w150,w3,w5,w1,w4],[7,1,3,2,9,6,5,8,4,13,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w3,w5,w1,w4],[14,8,6,15,4,2,9,0,3,1])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x2ef02ef02ef02ef02ef02ef02ef02ef0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2]),(0x33333333333333333333333333333333,3,[0,2,3]),(0x44444444444444444444444444444444,3,[2,3]),(0x88888888888888888888888888888888,3,[2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=2) s9_B s5_B s5_L rfl,mkSlice (w:=3) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s9_t : Tabs := (4,14,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (10,8)) (RL (4,14))) (RN (RL (13,12)) (RL (6,15)))) (RN (RN (RL (4,12)) (RL (10,14))) (RL (5,1)))) (RN (RN (RN (RL (13,15)) (RL (10,2))) (RN (RL (9,1)) (RL (13,1)))) (RN (RN (RL (9,8)) (RL (4,8))) (RL (4,0))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w3,w179,w1,w4],[16,15,8,1,2,7,3,6,5,4,9]),([w3,w5,w11,w1,w4],[5,2,1,4,10,6,11,3,12,7]),([w237,w3,w5,w1,w4],[5,2,1,4,3,11,10,13,9,7,14])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w3,w5,w1,w4],[17,18,1,3,2,6,15,0,8])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0xafafbc80afafbc80afafbc80afafbc8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xf0f00000f0f00000f0f00000f0f,3,[0,3,1]),(0x33330000333300003333000033330000,3,[0,2,3]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0x10101010101010101010101010101010,3,[3,4]),(0x20202020202020202020202020202020,3,[3,4]),(0x55555555555555555555555555555555,6,[2,1,3,4]),(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s3_B s3_L rfl,mkSlice (w:=16) s10_B s4_B s4_L rfl,mkSlice (w:=10) s10_B s4_B s4_L rfl,mkSlice (w:=4) s10_B s5_B s5_L rfl,mkSlice (w:=5) s10_B s5_B s5_L rfl,mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (6,[(0,2,3)]))) (RL (4,[]))) (RN (RN (RL (2,[])) (RL (5,[(2,2,3)]))) (RL (6,[])))) (RN (RN (RN (RL (3,[])) (RL (5,[(1,2,3)]))) (RL (5,[]))) (RN (RN (RL (1,[])) (RL (5,[(1,1,3),(2,2,3)]))) (RL (5,[(1,1,3)])))))
def s10_t : Tabs := (12,29,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (8,10)) (RL (27,29))) (RN (RL (11,10)) (RL (13,29)))) (RN (RN (RL (14,10)) (RL (27,30))) (RN (RL (6,4)) (RL (7,0))))) (RN (RN (RN (RL (3,1)) (RL (20,28))) (RN (RL (8,24)) (RL (12,28)))) (RN (RN (RL (9,1)) (RL (12,4))) (RL (14,30))))) (RN (RN (RN (RN (RL (20,16)) (RL (25,24))) (RN (RL (22,30)) (RL (8,0)))) (RN (RN (RL (17,1)) (RL (15,29))) (RL (17,16)))) (RN (RN (RN (RL (25,29)) (RL (6,30))) (RN (RL (3,2)) (RL (8,16)))) (RN (RN (RL (20,4)) (RL (14,28))) (RL (6,2)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w96,w55,w4,w12],[2,11,8,18,7]),([w13,w205,w4,w12],[7,10,31])]
noncomputable def s10_D3:=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w13,w55,w4,w12],[31,30,11,10,16,6,18,7,0,2,17]),([w1,w205,w4,w0,w12],[31,7,10,17,18,1,0]),([w89,w1,w55,w4,w12],[1,8,30,22,20,18,9,2,12]),([w96,w5,w55,w4,w0],[2,5,11,1,8,4,21,7,19,10,0]),([w96,w3,w1,w4,w12],[18,5,11,6,12,2,7,8,0]),([w3,w1,w73,w4,w12],[18,17,8,2,11,12,6,20])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w5,w13,w55,w4,w0],[31,30,10,14,5,21,0,1,3,2,11,6]),([w89,w5,w1,w55,w4,w0],[30,14,9,21,3,1,8,10,31,25,4,2,6,0]),([w16,w3,w1,w4,w12],[30,33,23,13,7,15,4,2,9,22,12,6,5,11,0]),([w134,w3,w4,w0,w12],[31,33,32,12,7,2,21,5,30,29]),([w3,w1,w8,w4,w12],[30,32,2,8,4,23,22,15,7,6,20,25,28]),([w89,w3,w1,w4,w12],[33,41,30,5,8,1,9,2,12,20,15,4,6,0]),([w3,w1,w264,w4,w0],[30,10,14,2,9,7,17,22,1,3,8,5]),([w96,w3,w5,w1,w4,w0],[12,3,2,5,8,1,9,11,0,7,6]),([w3,w5,w1,w73,w4,w0],[1,9,2,6,3,4,11,12,8,17,10,0]),([w3,w1,w4,w274,w0],[30,10,14,2,9,7,17,22,1,3,8,5])]
noncomputable def s10_G5x1:=[([w1,w55,w4,w0,w12],[31,30,1,10,14,3,0,9,7,2,4,15]),([w5,w11,w55,w4,w0],[31,30,2,15,9,8,1,3,21,5]),([w5,w1,w55,w4,w0,w225],[30,10,31,1,3,15,11,9,12,21,4,2,8]),([w244,w1,w4,w0,w12],[34,33,32,7,12,5,4,31,3]),([w3,w13,w1,w4,w12],[31,30,34,10,7,6,11,0,15,5,2]),([w3,w136,w4,w0,w12],[33,30,10,7,5,1,3,9,4,12,2,13,6]),([w3,w1,w36,w4,w0],[30,10,14,5,9,7,22,1,3,6,17,33,15,16]),([w3,w252,w1,w4,w0],[30,32,10,4,18,7,5,25,1,3,15])]
noncomputable def s10_D5:=(BN (BL s10_G5x0) (BL s10_G5x1))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LL s10_B s10_W s10_I4 s10_C5x1))
noncomputable def s10_G6x0:=[([w5,w1,w55,w4,w0],[31,1,26,11,13,0,6,30,4,14,19,24,16,9]),([w3,w1,w4,w0,w12],[37,33,30,31,16,4,0,3,26,32,12,19,1,9,14,13]),([w3,w5,w11,w1,w4,w0],[31,30,6,13,34,27,1,3,0,16,24,4]),([w130,w3,w5,w1,w4,w0],[31,30,13,34,27,8,3,4,5,1,16,24]),([w3,w5,w13,w1,w4,w0],[31,30,34,13,19,0,1,3,6,5,4,32,11]),([w16,w3,w5,w1,w4,w0],[31,30,13,34,6,23,3,1,11,0,5,32,4,2]),([w3,w5,w1,w8,w4,w0],[30,38,5,14,9,4,1,3,23,6,34,31,7,32,33,0,2,8,28]),([w3,w5,w1,w4,w0,w225],[33,32,39,16,12,1,3,30,27,4,19,11,31,28,8,0]),([w89,w3,w5,w1,w4,w0],[33,40,5,3,30,9,1,8,2,12,10,32,0,34,4,13,6,20]),([w234,w3,w5,w1,w4,w0],[30,32,2,1,3,25,34,31,4,23,7,15,10,8,5,20,0])]
noncomputable def s10_D6:=(BL s10_G6x0)
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
noncomputable def s10_G7x0:=[([w3,w5,w1,w4,w0],[35,36,16,4,0,31,6,3,26,14,9,11,1,19,13,24])]
noncomputable def s10_D7:=(BL s10_G7x0)
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LL s10_B s10_W s10_I6 s10_C7x0)
theorem s10_L : LowN true s10_R s10_T 8 := lowSearchT s10_B s10_I7 48 (rfl)
def s11_T : Nat := 0x2eeef0e02eeef0e02eeef0e02eeef0e0
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3,4]),(0xf0f00000f0f00000f0f00000f0f00000,3,[0,1,3]),(0x44004400440044004400440044004400,3,[2,4]),(0x88008800880088008800880088008800,3,[2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s1_B s1_L rfl,mkSlice (w:=20) s11_B s4_B s4_L rfl,mkSlice (w:=10) s11_B s5_B s5_L rfl,mkSlice (w:=11) s11_B s5_B s5_L rfl,mkSlice (w:=4) s11_B s6_B s6_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSlice (w:=8) s11_B s9_B s9_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (4,[(0,2,3)]))) (RN (RL (6,[(2,2,3)])) (RL (5,[(0,1,3)])))) (RN (RN (RL (1,[])) (RL (6,[]))) (RN (RL (4,[(1,0,1)])) (RL (5,[(2,1,3)]))))) (RN (RN (RN (RL (0,[])) (RL (5,[]))) (RN (RL (4,[])) (RL (6,[(0,2,3)])))) (RN (RN (RL (3,[])) (RL (5,[(0,1,2)]))) (RN (RL (5,[(0,1,2),(2,0,4)])) (RL (5,[(0,1,2),(2,1,3)]))))))
def s11_t : Tabs := (16,23,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (12,4)) (RL (22,2))) (RL (5,4))) (RN (RN (RL (29,31)) (RL (27,30))) (RL (26,30)))) (RN (RN (RN (RL (29,28)) (RL (17,16))) (RL (18,2))) (RN (RN (RL (17,1)) (RL (12,20))) (RL (6,4))))) (RN (RN (RN (RN (RL (18,16)) (RL (21,1))) (RL (22,30))) (RN (RN (RL (5,1)) (RL (12,24))) (RL (23,31)))) (RN (RN (RN (RL (14,30)) (RL (12,0))) (RL (25,24))) (RN (RL (6,2)) (RL (12,28)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w178,w37,w1,w0],[3,14,8,1,9,21,2,4,17]),([w103,w37,w11,w0],[2,14,1,17,16,3])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w170,w37,w1,w4,w0],[9,8,3,14,24,4,21,11,2,20,17,1,0]),([w16,w72,w37,w4,w0],[14,1,21,3,9,24,8,22,15,18,17]),([w103,w37,w1,w4,w0],[2,14,11,16,3,1,8,21,0]),([w107,w37,w11,w1,w0],[1,14,8,12,16,7,2,5,11,3,21,0]),([w177,w37,w11,w1,w0],[24,16,11,4,1,31,2,3]),([w16,w5,w37,w11,w0],[1,14,6,18,8,3,9,17,4,2]),([w3,w178,w5,w1,w0],[3,14,2,8,11,1,6,7,20,4,0]),([w103,w3,w5,w11,w0],[8,3,1,14,17,6,7,4,2,0]),([w16,w99,w3,w5,w11],[3,5,2,6,4,12,32,14])]
noncomputable def s11_D4:=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w72,w37,w1,w4,w0],[24,30,25,10,2,6,1,5,9,0,15,4,18]),([w107,w37,w1,w4,w0],[24,25,10,13,12,9,8,7,16,0,2,5,1]),([w5,w37,w11,w1,w0],[24,30,1,7,12,4,0,5,6,9,10,2,3]),([w16,w5,w37,w1,w4,w0],[10,1,5,3,9,13,7,0,24,25,8,4,2,11,12,18]),([w3,w107,w5,w11,w1,w0],[27,26,1,24,6,3,10,0,15,16,18]),([w3,w5,w1,w269,w0],[26,25,8,10,11,12,9,2,5,13,14,16,6,7]),([w3,w177,w5,w11,w1,w0],[27,24,7,4,2,3,5,1,6,0]),([w235,w3,w5,w11,w1,w0],[27,31,7,4,5,11,2,1,6]),([w3,w5,w17,w11,w1,w0],[3,5,2,12,11,7,28,32,4,20,23,1])]
noncomputable def s11_G5x1:=[([w5,w37,w13,w1,w4,w0],[1,10,5,12,6,7,3,2,25,24,8,11,9,13,4,20,22]),([w170,w3,w5,w1,w4,w0],[9,15,8,10,3,2,1,24,0,13,11,6,20,4,17]),([w16,w3,w72,w5,w4,w0],[3,1,10,6,24,18,11,13,9,22,21,2,5,17,0]),([w103,w3,w5,w1,w4,w0],[12,2,10,11,16,3,15,1,0,8,19,7,13]),([w99,w3,w5,w11,w1,w0],[26,12,2,5,3,4,8,28,11,9,16,20,1,0]),([w16,w3,w5,w11,w0],[26,39,15,1,9,14,5,8,18,0,3,6,28,4,17])]
noncomputable def s11_D5:=(BN (BL s11_G5x0) (BL s11_G5x1))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LL s11_B s11_W s11_I4 s11_C5x1))
noncomputable def s11_G6x0:=[([w5,w37,w1,w4,w0],[24,6,1,10,30,7,0,12,9,13,2,5]),([w3,w72,w5,w1,w4,w0],[24,25,29,10,27,6,0,4,7,2,12,19,26,1]),([w3,w107,w5,w1,w4,w0],[24,25,27,10,13,6,7,0,26,16,15,12,19,1]),([w231,w3,w5,w1,w4,w0],[24,26,25,8,10,27,13,12,15,5,2,19,7,0]),([w3,w5,w11,w1,w0],[35,29,7,24,2,0,12,1,26,5,4,3,6,15,9]),([w3,w5,w13,w1,w4,w0],[26,36,37,2,19,7,6,1,11,5,25,24,8,10,13,4,22,0]),([w16,w3,w5,w1,w4,w0],[26,28,38,15,19,7,13,0,27,1,25,8,4,5,2,10,11,18])]
noncomputable def s11_D6:=(BL s11_G6x0)
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_C6x0)
noncomputable def s11_G7x0:=[([w3,w5,w1,w4,w0],[33,34,6,7,29,2,24,0,19,15,13,1,10,9,5])]
noncomputable def s11_D7:=(BL s11_G7x0)
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_C7x0)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 48 (rfl)
def s12_T : Nat := 0xaaab8a80aaab8a80aaab8a80aaab8a8
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,4,[0,2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0x22002200220022002200220022002200,3,[2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=4) s12_B s2_B s2_L rfl,mkSlice (w:=9) s12_B s5_B s5_L rfl,mkSlice (w:=8) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (3,[(3,2,3),(1,4,1)]))) (RL (3,[(1,1,3),(0,2,3)]))) (RN (RN (RL (3,[(1,1,3),(2,2,3)])) (RL (3,[(1,1,3)]))) (RL (3,[(1,2,3)])))) (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (3,[(0,2,3)]))) (RN (RN (RL (4,[(0,1,2)])) (RL (4,[(1,1,3),(0,2,4)]))) (RL (4,[(0,1,2),(1,1,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (4,[(3,1,3),(3,4,2)]))) (RL (4,[(0,1,3)]))) (RN (RN (RL (3,[(3,2,3)])) (RL (3,[(0,2,3),(1,1,4)]))) (RL (4,[(2,1,3)])))) (RN (RN (RN (RL (3,[(2,2,3)])) (RL (3,[]))) (RL (4,[(1,1,3)]))) (RN (RL (4,[(3,1,3)])) (RL (4,[(0,1,2),(2,1,3)]))))))
def s12_t : Tabs := (23,33,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (12,4)) (RL (15,29))) (RL (12,8))) (RN (RL (12,28)) (RL (12,20)))) (RN (RN (RL (12,14)) (RL (13,29))) (RN (RL (5,4)) (RL (12,24))))) (RN (RN (RN (RL (25,24)) (RL (21,1))) (RN (RL (21,20)) (RL (12,10)))) (RN (RN (RL (15,14)) (RL (21,29))) (RN (RL (13,1)) (RL (5,29)))))) (RN (RN (RN (RN (RL (23,31)) (RL (7,1))) (RN (RL (27,31)) (RL (3,6)))) (RN (RN (RL (3,1)) (RL (17,16))) (RN (RL (11,31)) (RL (12,29))))) (RN (RN (RN (RL (15,31)) (RL (11,10))) (RN (RL (17,1)) (RL (25,29)))) (RN (RN (RL (5,1)) (RL (17,18))) (RN (RL (25,1)) (RL (3,2))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w3,w11,w0,w222],[3,2,1,7,5,18,19]),([w3,w1,w212,w12],[3,15,9,11,14,30,25,31]),([w3,w187,w1,w12],[3,9,16,11,4,1,14]),([w160,w11,w1,w12],[3,30,16,4,15]),([w3,w1,w204,w12],[24,15,1,9,16,11,3,14]),([w3,w184,w11,w0],[5,24,2,7,18,4,19,25])]
noncomputable def s12_G3x1:=[([w146,w3,w11,w0],[3,7,2,18,27,4,19,9]),([w88,w3,w11,w12],[14,19,1,4,9,7,15,18]),([w16,w3,w115,w12],[24,14,1,13,4,19,18]),([w151,w3,w1,w12],[3,9,11,16,4,15,25]),([w105,w3,w11,w12],[14,1,19,9,3]),([w16,w3,w192,w12],[3,14,1,13,4,19,18]),([w241,w3,w5,w11],[19,3,4,7,25,14,30])]
noncomputable def s12_G3x2:=[([w3,w180,w11,w0],[3,7,18,2,4,19,15]),([w3,w11,w123,w12],[3,14,1,13,4,19,18]),([w16,w3,w108,w11],[24,19,7,4,14,1,18,13]),([w104,w3,w11,w12],[3,14,4,19,9,7,15]),([w173,w11,w0,w12],[3,2,1,8,21]),([w240,w3,w4,w12],[11,2,14,19,27,3,15]),([w16,w3,w183,w11],[3,19,7,4,14,1,18,13])]
noncomputable def s12_D3:=(BN (BL s12_G3x0) (BN (BL s12_G3x1) (BL s12_G3x2)))
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x1 : K true s12_T s12_t 2 s12_D2 s12_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x2 : K true s12_T s12_t 2 s12_D2 s12_G3x2 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LN (LL s12_B s12_W s12_I2 s12_C3x0) (LN (LL s12_B s12_W s12_I2 s12_C3x1) (LL s12_B s12_W s12_I2 s12_C3x2)))
noncomputable def s12_G4x0:=[([w3,w180,w1,w4,w0],[3,23,7,12,4,10,2,11,27,18,0]),([w3,w5,w1,w212,w0],[3,15,23,12,6,10,20,11,2,31,0]),([w159,w47,w5,w11,w0],[8,4,16,7,6,3,26,2,27,1]),([w173,w1,w4,w0,w12],[3,13,2,10,17,1,21,0]),([w3,w11,w1,w66,w0],[3,7,5,4,16,2,15,1,8,18]),([w3,w5,w1,w204,w0],[32,1,11,2,15,16,6,27,10,29,0])]
noncomputable def s12_G4x1:=[([w245,w3,w1,w4,w0],[6,3,18,4,5,17,24,34,20,19,1,31]),([w16,w3,w108,w1,w4],[24,2,13,12,4,14,7,9,29,25,19,16,0]),([w104,w3,w1,w4,w12],[3,2,9,12,7,1,8,14,0]),([w45,w171,w1,w4,w12],[4,8,10,13,2,3,24,30,25,9]),([w3,w17,w11,w1,w12],[3,16,5,7,38,4,21,15,0]),([w129,w3,w11,w1,w12],[3,16,5,7,42,14]),([w16,w3,w11,w1,w12],[3,16,5,7,4,2,1,8,14]),([w16,w3,w11,w0,w12],[3,2,1,7,5,6,4,19]),([w128,w3,w11,w0,w12],[3,1,2,13,48,19])]
noncomputable def s12_G4x2:=[([w3,w5,w11,w0,w221],[3,2,1,26,21,4,8,18,16,0]),([w47,w3,w5,w85,w0],[23,29,4,28,3,26,10,2,7,8,25]),([w3,w5,w187,w1,w0],[3,5,16,9,2,1,15,24,11,18,10,0]),([w3,w254,w11,w1,w0],[3,7,5,4,16,1,2,8,18,10]),([w160,w5,w11,w1,w0],[3,7,5,16,6,30,15,0]),([w172,w3,w5,w11,w0],[2,1,4,9,5,6,3,8,0])]
noncomputable def s12_G4x3:=[([w146,w3,w1,w4,w0],[3,2,7,10,5,6,9,4,24,29,25,0]),([w3,w80,w11,w0],[5,3,7,1,2,9,4,18,16,0]),([w88,w3,w1,w4,w12],[2,9,3,11,4,14,0,7,8,34,30,27,25]),([w16,w47,w3,w4,w12],[4,2,1,17,12,5,14,7,19]),([w3,w1,w4,w123,w12],[3,13,14,2,4,1,5,8,27,21,0]),([w16,w74,w3,w4,w12],[2,12,1,11,13,14,8,4,17,3,19,0]),([w3,w1,w83,w12],[17,3,13,1,9,12,15,4,10,0]),([w128,w3,w13,w4,w12],[3,1,2,13,11,51,27,19]),([w105,w3,w1,w4,w12],[14,1,2,17,9,12,3,0]),([w16,w3,w136,w4,w12],[3,4,8,13,1,2,7,19])]
noncomputable def s12_G4x4:=[([w47,w3,w11,w0,w12],[2,1,8,3,4,5,0,7,26,6,16]),([w74,w3,w11,w0,w12],[4,5,6,11,7,3,15,8,2,1,16,0]),([w75,w3,w11,w1,w12],[1,2,8,7,9,6,3,4,16,26,15,0]),([w151,w3,w5,w1,w0],[3,16,6,11,2,20,10,23,15,25,28,14,0]),([w45,w3,w11,w1,w12],[6,9,2,8,4,3,0,7,1,11,15]),([w16,w3,w11,w12],[3,4,14,1,19,5,7,8,13,0])]
noncomputable def s12_G4x5:=[([w3,w1,w4,w0,w222],[3,2,10,17,1,7,5,6,12,0]),([w3,w1,w115,w0,w12],[24,8,2,13,1,15,4,27,18,16,0]),([w3,w1,w83,w0,w12],[3,13,15,10,2,1,12]),([w3,w1,w270,w0,w12],[3,13,15,10,2,1,12]),([w3,w1,w85,w0,w12],[3,13,8,10,2,1,21]),([w3,w1,w271,w0,w12],[3,13,8,2,1,15,4,14,27,18,21])]
noncomputable def s12_G4x6:=[([w3,w80,w11,w1,w0],[3,7,6,4,16,5,10]),([w3,w108,w11,w1,w0],[13,5,4,24,2,1,8,18,16,15,0]),([w104,w3,w5,w11,w0],[3,7,8,5,1,2,19,18,4,0]),([w45,w16,w3,w5,w11],[8,6,5,9,2,1,19,7,14]),([w45,w3,w1,w36,w4],[10,9,2,8,3,11,4,12,7,25]),([w3,w11,w0,w12,w141],[3,2,1,13,49,8,15,21,0]),([w3,w183,w11,w1,w0],[13,5,4,3,2,1,8,18,16,15,0]),([w16,w99,w3,w5,w11],[3,7,6,21,14,1,0,4,19,2])]
noncomputable def s12_G4x7:=[([w47,w3,w80,w11,w0],[1,2,16,4,3,26,7,18]),([w3,w195,w1,w4,w12],[3,9,12,11,2,4,14,8,15,0]),([w45,w3,w1,w83,w12],[10,9,6,15,3,11,32,4]),([w3,w11,w0,w12,w62],[3,2,1,13,8,26,15,21,38,5,18]),([w158,w3,w1,w4,w12],[8,2,12,9,17,1,3,4,0]),([w3,w13,w4,w12,w141],[3,1,2,11,13,17,8,21,18,0]),([w16,w134,w3,w4,w12],[3,13,2,1,4,0,19,18,14,12]),([w3,w11,w1,w36,w0],[3,7,5,4,16,2,15,1,8,18]),([w3,w184,w1,w4,w0],[5,24,7,1,4,10,2,3,27,12,29,0])]
noncomputable def s12_G4x8:=[([w3,w5,w11,w0,w123],[3,7,28,6,1,5,19,4,0]),([w3,w11,w13,w1,w12],[3,2,1,11,16,5,15,38,21]),([w3,w5,w17,w11,w62],[3,5,6,7,4,30,26,19,21,31,15,0]),([w16,w3,w5,w11,w223],[3,21,5,6,8,7,20,14]),([w129,w3,w5,w11,w62],[3,5,7,19,21,4,25,50,26,31,2,18,14])]
noncomputable def s12_G4x9:=[([w88,w3,w5,w11,w0],[2,6,1,3,26,8,0,7,34,4,16]),([w16,w3,w5,w115,w0],[11,7,2,1,6,27,18,4,19,0]),([w16,w75,w3,w5,w11],[5,2,6,8,9,19,4,7,3,14,20,0]),([w3,w5,w255,w1,w0],[3,7,23,15,5,4,2,18,31,34,25,14]),([w3,w192,w1,w0,w12],[3,2,13,8,1,15,4,5,18,16,0]),([w105,w3,w5,w11,w0],[5,1,2,19,6,9,3,0])]
noncomputable def s12_D4:=(BN (BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BN (BL s12_G4x2) (BL s12_G4x3))) (BN (BN (BN (BL s12_G4x4) (BL s12_G4x5)) (BL s12_G4x6)) (BN (BL s12_G4x7) (BN (BL s12_G4x8) (BL s12_G4x9)))))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x3 : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x4 : K true s12_T s12_t 3 s12_D3 s12_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x5 : K true s12_T s12_t 3 s12_D3 s12_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x6 : K true s12_T s12_t 3 s12_D3 s12_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x7 : K true s12_T s12_t 3 s12_D3 s12_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x8 : K true s12_T s12_t 3 s12_D3 s12_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x9 : K true s12_T s12_t 3 s12_D3 s12_G4x9 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LN (LL s12_B s12_W s12_I3 s12_C4x2) (LL s12_B s12_W s12_I3 s12_C4x3))) (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x4) (LL s12_B s12_W s12_I3 s12_C4x5)) (LL s12_B s12_W s12_I3 s12_C4x6)) (LN (LL s12_B s12_W s12_I3 s12_C4x7) (LN (LL s12_B s12_W s12_I3 s12_C4x8) (LL s12_B s12_W s12_I3 s12_C4x9)))))
noncomputable def s12_G5x0:=[([w47,w3,w80,w1,w4,w0],[34,12,4,1,2,22,20,7,17,0]),([w88,w3,w5,w1,w4,w0],[6,2,11,20,10,0,12,34,9,7,8,4,28,23]),([w3,w5,w1,w115,w0],[34,35,6,22,12,7,4,2,1,0,5,17]),([w16,w75,w3,w5,w1,w4],[5,2,6,1,10,7,20,12,0,4,29,11,14]),([w3,w5,w1,w83,w0],[34,17,5,11,6,15,9,0,1,12,32,10,3]),([w3,w1,w4,w0,w12,w62],[3,2,13,36,6,5,10,20,38,0,21]),([w3,w5,w1,w85,w0],[56,35,3,2,4,10,1,7,8,5,6,11,9,12,0]),([w105,w3,w5,w1,w4,w0],[5,17,1,10,2,9,6,12,0,3]),([w247,w3,w5,w1,w4,w0],[5,17,1,2,9,6,8,4,7,14]),([w3,w253,w1,w4,w0],[50,36,35,11,6,3,10,2,9,4,5,17,1,8])]
noncomputable def s12_G5x1:=[([w246,w3,w5,w11,w1,w0],[34,4,16,6,5,3,7,20,1,11,0]),([w159,w3,w5,w11,w1,w0],[34,4,16,5,6,7,3,1,30,0]),([w3,w5,w17,w11,w1,w0],[3,6,7,5,16,0,34,37,4,15,25,1,8]),([w129,w3,w5,w11,w1,w0],[3,7,6,5,16,44,0,4,10,2,31,8]),([w3,w5,w256,w1,w0],[51,35,36,3,2,7,6,17,8,16,5,1,9,4])]
noncomputable def s12_G5x2:=[([w47,w3,w5,w11,w0],[34,4,12,6,0,22,26,1,2,35,8,5]),([w16,w47,w3,w5,w4,w0],[5,2,1,10,20,34,12,17,6,4,7,28,14,22,0]),([w3,w5,w1,w4,w0,w123],[11,28,7,23,6,17,5,1,0,12,4]),([w74,w3,w5,w11,w0],[34,35,6,12,11,7,4,2,1,0,26,8,5]),([w16,w74,w3,w5,w4,w0],[5,2,6,1,12,11,7,10,0,8,4,22,14]),([w171,w3,w1,w4,w0,w12],[34,8,10,1,2,17,3,13,5,0]),([w230,w3,w1,w4,w0,w12],[34,8,10,2,1,3,7,13,5,0]),([w3,w1,w4,w0,w12,w141],[3,2,13,10,1,0,34,47,14,27,5,8,21]),([w3,w5,w11,w0,w62],[48,7,2,35,4,3,1,6,0,5,9,20,39,37,8]),([w16,w3,w5,w11,w1,w0],[3,7,6,5,2,1,35,16,8,10,0])]
noncomputable def s12_G5x3:=[([w47,w3,w1,w4,w0,w12],[1,2,4,6,0,17,22,5,7,10,36,26,20,21]),([w74,w3,w1,w4,w0,w12],[34,2,5,6,4,0,1,17,22,36,11,7]),([w104,w3,w5,w1,w4,w0],[22,7,6,2,12,5,9,1,0,8,10]),([w45,w3,w1,w4,w0,w12],[34,8,10,2,1,3,36,11,5,0]),([w45,w16,w3,w5,w1,w4],[6,5,2,12,3,34,10,9,1,7,14,16,29,11,0]),([w16,w3,w1,w4,w12],[38,12,13,3,5,0,2,4,1,14,36,34]),([w3,w136,w1,w4,w0,w12],[3,1,13,2,43,4,7,8,10,5,15,27,6,0])]
noncomputable def s12_G5x4:=[([w47,w3,w5,w11,w1,w0],[34,4,12,6,22,35,20,1,2,0]),([w47,w3,w5,w4,w0,w62],[1,5,2,29,4,17,6,7,28,10,8,22,20,12,0]),([w75,w3,w5,w11,w1,w0],[34,6,1,2,8,0,5,9,11,35,13,26]),([w3,w5,w195,w1,w4,w0],[20,11,6,12,5,9,2,0,10,34,8,15]),([w45,w3,w5,w11,w1,w0],[5,6,2,8,0,1,9,3,7,35,4,11,30,15]),([w45,w3,w5,w13,w1,w4],[6,2,5,8,29,9,1,7,12,4,16,3,11,10,0]),([w16,w3,w1,w4,w0,w12],[3,2,1,7,6,5,36,10,4,12,0]),([w128,w3,w1,w4,w0,w12],[3,13,2,1,10,45,0,8,14,6,18,12]),([w3,w5,w11,w1,w0,w223],[3,5,7,6,46,8,20,4,23,21,25,1,16,0]),([w3,w5,w11,w13,w1,w0],[3,6,7,23,35,1,11,16,0,2,40,15,37])]
noncomputable def s12_G5x5:=[([w3,w80,w1,w4,w0],[34,9,1,22,7,12,6,0,4,17,10,2]),([w3,w108,w1,w4,w0],[34,36,2,5,6,24,10,13,8,1,0,9]),([w75,w3,w1,w4,w12],[34,36,2,9,6,20,13,10,8,0,24,4,1]),([w45,w3,w1,w4,w12],[34,8,10,2,0,3,11,9,6,36,4,1]),([w3,w13,w1,w4,w12],[42,11,36,8,12,5,2,0,17,3,1,13,38,41,4]),([w134,w3,w1,w4,w0,w12],[7,2,24,4,8,5,42,41,1,0,10,6,13,15,18]),([w3,w1,w36,w4,w0],[55,36,11,10,6,17,3,2,5,4,12,1,0,8])]
noncomputable def s12_G5x6:=[([w3,w5,w1,w4,w0,w221],[11,20,28,23,6,17,1,0,10,2,21,4,34,12]),([w45,w3,w5,w1,w83,w0],[34,10,15,5,6,22,32,11,1,9,0]),([w3,w11,w1,w0,w12],[3,34,0,7,5,1,6,4,2,8,13]),([w99,w3,w5,w11,w1,w0],[7,3,6,8,5,4,39,0,40,2,35,16,21,1,31]),([w16,w3,w5,w11,w0],[49,7,2,3,1,0,6,8,5,16,35,39]),([w158,w3,w5,w1,w4,w0],[5,17,2,12,6,9,8,1,0,3,34]),([w172,w3,w5,w1,w4,w0],[6,10,1,2,17,4,9,5,0,3,34])]
noncomputable def s12_D5:=(BN (BN (BL s12_G5x0) (BN (BN (BL s12_G5x1) (BL s12_G5x2)) (BL s12_G5x3))) (BN (BL s12_G5x4) (BN (BL s12_G5x5) (BL s12_G5x6))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x1) (LL s12_B s12_W s12_I4 s12_C5x2)) (LL s12_B s12_W s12_I4 s12_C5x3))) (LN (LL s12_B s12_W s12_I4 s12_C5x4) (LN (LL s12_B s12_W s12_I4 s12_C5x5) (LL s12_B s12_W s12_I4 s12_C5x6))))
noncomputable def s12_G6x0:=[([w47,w3,w5,w1,w4,w0],[34,6,12,0,1,21,23,5,35,17,36,22,20,33]),([w74,w3,w5,w1,w4,w0],[34,35,6,12,13,0,5,17,23,1,11,22,36,33]),([w75,w3,w5,w1,w4,w0],[34,36,23,13,20,0,28,5,6,9,11,35,8]),([w45,w3,w5,w1,w4,w0],[34,5,8,0,6,28,23,36,22,9,35,11,1]),([w3,w1,w4,w0,w12],[54,34,0,22,13,17,28,1,23,5,36,33,6,8]),([w3,w5,w11,w1,w0],[40,34,0,20,9,12,7,5,6,1,35,11,23,8,33]),([w3,w5,w13,w1,w4,w0],[36,43,44,11,6,8,0,5,23,17,12,22,37,35,34,1,29]),([w3,w5,w1,w4,w0,w62],[35,45,46,20,11,6,0,28,1,23,4,9,36,37,5,34,29]),([w16,w3,w5,w1,w4,w0],[47,37,11,7,0,6,2,36,35,10,12,5,1,22,34,14]),([w21,w3,w5,w1,w4,w0],[36,41,39,35,22,6,0,5,8,2,4,34,10,12,17,1,9,14])]
noncomputable def s12_D6:=(BL s12_G6x0)
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
noncomputable def s12_G7x0:=[([w3,w5,w1,w4,w0],[52,53,32,0,8,12,6,9,34,5,13,1,17,23,22,28,33])]
noncomputable def s12_D7:=(BL s12_G7x0)
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_C7x0)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 48 (rfl)
def stop_T : Nat := 0xcfcfcfcfdfca8a80cfcfcfcfdfca8a8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,16,24),(4,2,18),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f000000000f0f0f0f,4,[1,4,3,0]),(0x33330000333300003333000033330000,4,[2,0,3,5]),(0x5050505050505050505050505050505,4,[1,4,3,5]),(0xf000f00000000000f000f00,3,[1,4,0]),(0x55550000000000005555000000000000,3,[1,2,3]),(0xaaaa000000000000aaaa000000000000,3,[1,2,3]),(0x55005500000000005500550000000000,3,[1,2,4]),(0xaa00aa0000000000aa00aa0000000000,3,[1,2,4]),(0xaa000000aa000000aa000000aa000000,3,[1,2,5]),(0x10001000100010001000100010001000,3,[4,5]),(0x40004000400040004000400040004000,3,[4,5]),(0x55550000555500005555000055550000,5,[1,2,3,5]),(0x33003300330033003300330033003300,6,[2,0,4,5]),(0x11111111111111111111111111111111,6,[2,4,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[1,0,2,4,5]),(0x55555555555555555555555555555555,8,[1,2,4,3,5]),(0x33333333333333333333333333333333,8,[2,0,4,3,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=8) stop_B s3_B s3_L rfl,mkSlice (w:=48) stop_B s4_B s4_L rfl,mkSlice (w:=49) stop_B s4_B s4_L rfl,mkSlice (w:=40) stop_B s4_B s4_L rfl,mkSlice (w:=41) stop_B s4_B s4_L rfl,mkSlice (w:=25) stop_B s4_B s4_L rfl,mkSlice (w:=12) stop_B s5_B s5_L rfl,mkSlice (w:=14) stop_B s5_B s5_L rfl,mkSlice (w:=16) stop_B s6_B s6_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=8) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (12,[(1,2,3)]))) (RN (RL (16,[(1,1,4),(0,2,3),(1,2,4)])) (RL (15,[(1,0,1),(0,2,3),(0,1,6)])))) (RN (RN (RL (16,[(1,1,4),(0,0,4),(0,2,3)])) (RL (16,[(0,2,3),(0,4,5)]))) (RL (15,[(0,2,3),(0,4,5)])))) (RN (RN (RN (RL (14,[(2,3,4)])) (RL (15,[(1,0,1),(0,2,3)]))) (RN (RL (14,[(1,0,2),(1,3,4)])) (RL (16,[(1,1,4),(2,2,4),(3,2,5),(3,7,3)])))) (RN (RN (RL (12,[(1,1,3)])) (RL (14,[(1,1,4),(0,2,4),(3,6,3)]))) (RL (16,[(0,2,3),(2,4,5),(1,6,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (16,[(1,1,4),(0,2,4)]))) (RN (RL (12,[])) (RL (16,[(0,2,3),(0,4,5),(2,0,6)])))) (RN (RN (RL (15,[(1,0,1),(0,1,4)])) (RL (16,[(1,2,4),(0,0,5)]))) (RL (15,[(1,0,1),(0,1,2),(3,6,4)])))) (RN (RN (RN (RL (14,[(1,1,4),(2,2,4)])) (RL (16,[(0,0,2),(3,5,4)]))) (RL (14,[(0,2,3),(1,3,4)]))) (RN (RN (RL (16,[(0,0,2),(2,2,4)])) (RL (16,[(1,1,4),(0,2,4),(1,2,5)]))) (RL (14,[(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (14,[(1,1,4),(1,0,2)]))) (RN (RL (7,[])) (RL (16,[(0,0,4),(1,2,5),(0,3,6)])))) (RN (RN (RL (16,[(0,0,4)])) (RL (16,[(0,2,3),(0,2,4)]))) (RL (16,[(1,1,4),(0,0,4),(2,2,6)])))) (RN (RN (RN (RL (14,[(1,1,4),(0,2,4)])) (RL (16,[(0,0,2),(0,5,4)]))) (RN (RL (15,[(0,1,2),(1,0,5)])) (RL (16,[(0,2,3),(2,4,5),(1,6,1),(2,2,4)])))) (RN (RN (RL (15,[(2,1,4)])) (RL (16,[(1,1,4),(0,2,3),(3,4,6)]))) (RL (15,[]))))) (RN (RN (RN (RN (RL (1,[])) (RL (16,[(1,1,4),(1,2,5)]))) (RN (RL (14,[(1,1,4),(0,2,3)])) (RL (16,[(1,1,4),(0,0,5),(2,0,4)])))) (RN (RN (RL (16,[(1,1,4),(0,0,2),(2,2,4)])) (RL (16,[(3,2,4),(3,5,3)]))) (RL (16,[(0,0,4),(1,1,5),(0,2,3)])))) (RN (RN (RN (RL (15,[(0,1,4),(0,2,3)])) (RL (16,[(2,0,4),(3,5,2)]))) (RL (15,[(0,1,4),(2,2,5)]))) (RN (RN (RL (16,[(0,2,3),(2,0,5)])) (RL (16,[(1,1,4),(1,2,5),(0,3,6)]))) (RL (15,[(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (16,[(2,2,4)]))) (RN (RL (15,[(1,0,1),(0,2,3),(2,2,4)])) (RL (16,[(0,0,2),(3,5,4),(3,6,3)])))) (RN (RN (RL (16,[(0,0,2),(1,1,5),(0,2,3)])) (RL (16,[(0,2,3),(3,4,5)]))) (RL (16,[(2,2,4),(3,5,0)])))) (RN (RN (RN (RL (16,[(0,0,2)])) (RL (14,[(1,0,2),(0,3,4)]))) (RN (RL (14,[(1,0,2),(3,3,4)])) (RL (15,[(0,2,3),(0,1,5),(1,0,1),(3,6,7)])))) (RN (RN (RL (14,[(2,2,4)])) (RL (14,[(1,1,4),(2,2,4),(3,6,3)]))) (RL (16,[(0,2,3),(0,2,4),(1,1,6)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (16,[(1,1,4),(3,2,4)]))) (RN (RL (15,[(0,1,2)])) (RL (16,[(1,1,4),(2,2,4),(2,0,2)])))) (RN (RN (RL (16,[(0,0,2),(1,1,5)])) (RL (16,[(3,2,4),(1,5,1)]))) (RL (15,[(1,0,1),(0,1,4),(2,2,6)])))) (RN (RN (RN (RL (14,[(1,1,4),(0,3,4)])) (RL (16,[(0,0,4),(1,2,5)]))) (RL (15,[(0,1,2),(2,2,4)]))) (RN (RN (RL (14,[(0,2,4),(1,1,5)])) (RL (16,[(1,1,4),(2,2,4),(0,2,5)]))) (RL (14,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (11,[(1,0,1)])) (RL (14,[(1,1,4),(0,2,5)]))) (RN (RL (16,[(1,1,4),(0,0,4),(2,2,6),(0,2,3)])) (RL (16,[(2,0,4),(0,2,3),(1,5,6)])))) (RN (RN (RL (14,[(1,3,4)])) (RL (16,[(0,2,4),(1,1,5)]))) (RL (16,[(1,1,4),(2,2,4),(3,6,0)])))) (RN (RN (RN (RL (14,[(1,1,4),(1,0,2),(2,3,4)])) (RL (14,[(0,2,3),(2,5,4)]))) (RL (15,[(0,1,2),(3,5,4)]))) (RN (RN (RL (14,[(3,3,4)])) (RL (16,[(1,1,4),(0,2,3),(1,2,5)]))) (RL (14,[]))))) (RN (RN (RN (RN (RL (14,[(1,1,4),(2,3,4)])) (RL (16,[(1,1,4),(3,2,5)]))) (RN (RL (16,[(1,1,4),(0,0,5)])) (RL (16,[(1,1,4),(0,2,3),(0,4,6),(2,0,7)])))) (RN (RN (RL (16,[(0,0,4),(2,2,5),(0,2,3)])) (RL (16,[(1,1,4),(0,0,2),(0,6,4)]))) (RL (16,[(0,2,3),(0,4,5),(1,2,4)])))) (RN (RN (RN (RL (16,[(0,2,3),(0,0,5)])) (RL (15,[(0,2,3),(0,1,5)]))) (RL (14,[(0,2,4),(3,5,3)]))) (RN (RN (RL (15,[(0,2,3),(2,2,4)])) (RL (16,[(2,2,4),(2,0,2)]))) (RL (16,[(0,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (16,[(1,2,4)]))) (RN (RL (16,[(1,1,4),(1,2,4),(0,3,6)])) (RL (12,[(0,2,3),(1,1,4)])))) (RN (RN (RL (16,[(1,1,4),(2,0,4),(0,2,3)])) (RL (16,[(0,2,3),(1,4,5)]))) (RL (15,[(0,2,3),(2,4,5)])))) (RN (RN (RN (RL (14,[(1,0,2),(0,2,3)])) (RL (15,[(1,0,1),(0,2,4)]))) (RN (RL (15,[(1,0,1),(2,2,4)])) (RL (16,[(0,0,2),(0,2,3),(2,0,6)])))) (RN (RN (RL (16,[(2,0,2)])) (RL (16,[(1,1,4),(2,0,4),(3,6,2)]))) (RL (16,[(0,2,3),(2,4,5),(2,2,4)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (16,[(1,1,4),(1,2,4)]))) (RN (RL (13,[])) (RL (16,[(0,2,3),(3,4,5),(1,2,4)])))) (RN (RN (RL (12,[(2,2,3)])) (RL (16,[(1,2,4),(0,3,5)]))) (RL (15,[(1,0,1),(0,1,2),(2,2,4)])))) (RN (RN (RN (RL (16,[(1,1,4),(2,0,4)])) (RL (16,[(2,0,2),(3,5,3)]))) (RL (14,[(0,2,3),(2,3,4)]))) (RN (RN (RL (14,[(2,2,3),(2,3,4)])) (RL (16,[(1,1,4),(0,2,4),(2,2,5)]))) (RL (15,[(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (14,[(1,1,4),(2,2,3)]))) (RN (RL (15,[(0,2,3),(2,4,5),(2,2,4)])) (RL (16,[(2,0,4),(3,5,3),(0,6,2)])))) (RN (RN (RL (15,[(0,2,4)])) (RL (16,[(0,2,3),(1,2,4)]))) (RL (16,[(1,1,4),(2,0,4),(2,3,6)])))) (RN (RN (RN (RL (14,[(1,0,2),(2,3,4)])) (RL (14,[(0,2,3),(0,5,4)]))) (RL (14,[(0,2,3),(1,0,5)]))) (RN (RN (RL (16,[(2,0,4)])) (RL (16,[(1,1,4),(0,2,3),(0,2,4)]))) (RL (16,[]))))) (RN (RN (RN (RN (RL (15,[(2,2,4)])) (RL (16,[(1,1,4),(2,2,5)]))) (RN (RL (16,[(1,1,4),(2,0,2)])) (RL (16,[(1,1,4),(2,0,4),(3,6,3),(0,7,2)])))) (RN (RN (RL (15,[(1,0,1),(0,1,4),(0,2,3)])) (RL (12,[(1,1,3),(0,2,3)]))) (RL (16,[(0,2,3),(0,0,5),(1,1,6)])))) (RN (RN (RN (RL (16,[(0,0,4),(0,2,3)])) (RL (14,[(2,2,4),(3,5,3)]))) (RL (16,[(0,0,4),(2,2,5)]))) (RN (RN (RL (16,[(0,2,3),(2,2,4)])) (RL (16,[(1,1,4),(3,2,5),(3,6,3)]))) (RL (16,[(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (16,[(3,2,4)]))) (RN (RL (15,[(0,1,4),(2,2,5),(0,2,3)])) (RL (16,[(0,0,4),(1,2,5),(0,2,3)])))) (RN (RN (RL (15,[(0,1,4)])) (RL (16,[(0,2,3),(2,4,5)]))) (RL (12,[(1,1,3),(2,2,3)])))) (RN (RN (RN (RL (14,[(0,3,4)])) (RL (12,[(3,2,3)]))) (RN (RL (14,[(0,2,3),(1,1,5)])) (RL (16,[(0,2,3),(0,4,5),(1,2,4),(3,6,7)])))) (RN (RN (RL (14,[(0,2,4)])) (RL (16,[(1,1,4),(0,2,3),(0,4,6)]))) (RL (15,[(1,0,1),(0,1,2),(3,6,4),(3,7,3)]))))) (RN (RN (RN (RN (RL (16,[(1,1,4),(0,2,3),(2,2,4)])) (RL (16,[(1,1,4),(0,2,5)]))) (RN (RL (16,[(1,1,4),(0,0,2)])) (RL (14,[(1,1,4),(1,0,2),(0,2,4),(3,7,3)])))) (RN (RN (RL (16,[(0,0,2),(0,2,3)])) (RL (16,[(3,2,4),(3,5,0)]))) (RL (15,[(0,1,2),(3,5,4),(3,6,3)])))) (RN (RN (RN (RL (14,[(1,0,2),(0,2,4)])) (RL (15,[(2,1,4),(3,5,3)]))) (RL (16,[(0,0,4),(1,1,5)]))) (RN (RN (RL (16,[(2,0,4),(0,2,3)])) (RL (16,[(1,1,4),(2,2,4),(3,2,5)]))) (RL (14,[(2,2,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (14,[(1,1,4),(2,2,5)]))) (RN (RL (15,[(1,0,1),(0,1,4),(2,2,6),(0,2,3)])) (RL (16,[(0,2,3),(0,4,5),(1,1,6)])))) (RN (RN (RL (16,[(1,1,4),(2,2,4)])) (RL (14,[(0,3,4),(1,1,5)]))) (RL (11,[(2,0,1)])))) (RN (RN (RN (RL (16,[(1,1,4),(0,0,4)])) (RL (14,[(0,2,3),(3,5,4)]))) (RL (16,[(0,0,2),(1,2,4)]))) (RN (RN (RL (16,[(1,1,4),(0,2,3)])) (RL (16,[(1,1,4),(0,2,3),(2,2,5)]))) (RL (16,[(1,1,4)]))))) (RN (RN (RN (RN (RL (14,[(0,2,3)])) (RL (15,[(1,0,1),(0,1,2)]))) (RN (RL (16,[(1,1,4),(2,0,5)])) (RL (16,[(1,1,4),(0,2,4),(1,2,5),(3,6,7)])))) (RN (RN (RL (11,[(0,2,3)])) (RL (16,[(0,0,2),(1,1,4),(3,5,6)]))) (RL (16,[(0,2,3),(1,4,5),(2,2,4)])))) (RN (RN (RN (RL (14,[(1,1,4),(1,0,2),(0,2,4)])) (RL (15,[(0,2,3),(2,1,5)]))) (RL (16,[(2,0,4),(2,3,5)]))) (RN (RN (RL (14,[(3,3,4),(1,5,1)])) (RL (14,[(1,0,2),(0,2,4),(3,6,3)]))) (RL (12,[(0,2,3)])))))))))
def stop_t : Tabs := (213,84,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (24,16)) (RL (19,2))) (RL (5,4))) (RN (RN (RL (30,62)) (RL (3,1))) (RL (13,61)))) (RN (RN (RN (RL (27,25)) (RL (5,17))) (RL (34,6))) (RN (RL (47,60)) (RL (28,60))))) (RN (RN (RN (RN (RL (18,10)) (RL (20,0))) (RL (45,63))) (RN (RL (29,25)) (RL (21,25)))) (RN (RN (RN (RL (24,8)) (RL (11,62))) (RL (5,1))) (RN (RL (59,62)) (RL (3,10)))))) (RN (RN (RN (RN (RN (RL (58,56)) (RL (52,60))) (RL (18,16))) (RN (RN (RL (46,62)) (RL (50,60))) (RL (24,9)))) (RN (RN (RN (RL (24,56)) (RL (20,60))) (RL (3,2))) (RN (RL (18,2)) (RL (3,6))))) (RN (RN (RN (RN (RL (34,10)) (RL (5,16))) (RL (58,62))) (RN (RL (36,4)) (RL (24,48)))) (RN (RN (RN (RL (13,1)) (RL (26,60))) (RL (11,9))) (RN (RL (20,16)) (RL (55,61))))))) (RN (RN (RN (RN (RN (RN (RL (24,25)) (RL (24,40))) (RL (21,48))) (RN (RN (RL (58,63)) (RL (59,60))) (RL (21,4)))) (RN (RN (RN (RL (53,61)) (RL (24,60))) (RL (31,62))) (RN (RL (50,48)) (RL (44,60))))) (RN (RN (RN (RN (RL (53,63)) (RL (46,60))) (RL (50,62))) (RN (RL (44,40)) (RL (36,32)))) (RN (RN (RN (RL (37,33)) (RL (27,62))) (RL (42,2))) (RN (RL (54,62)) (RL (50,2)))))) (RN (RN (RN (RN (RN (RL (5,12)) (RL (20,48))) (RL (59,61))) (RN (RN (RL (7,4)) (RL (31,60))) (RL (52,48)))) (RN (RN (RN (RL (29,63)) (RL (58,60))) (RL (45,61))) (RN (RL (28,4)) (RL (13,4))))) (RN (RN (RN (RN (RL (20,4)) (RL (29,60))) (RL (34,2))) (RN (RL (29,61)) (RL (28,16)))) (RN (RN (RN (RL (34,32)) (RL (58,61))) (RL (5,33))) (RN (RL (52,4)) (RL (5,0)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D1 : BTree StP := BL []
theorem stop_I1 : LevelNT true stop_T 1 stop_D1 := levelEmpty
noncomputable def stop_G2x0:=[([w50,w60,w2],[22,38,17,56,55,5])]
noncomputable def stop_D2:=(BL stop_G2x0)
set_option maxHeartbeats 0 in theorem stop_C2x0 : K true stop_T stop_t 1 stop_D1 stop_G2x0 = true := rfl
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := (LL stop_B stop_W stop_I1 stop_C2x0)
noncomputable def stop_G3x0:=[([w9,w65,w6,w7],[38,1,22,31,17,50]),([w65,w6,w2,w19],[22,38,17,13,60,56,55,34,46]),([w9,w33,w6,w7],[38,1,12,22,31,5]),([w9,w50,w6,w7],[38,1,12,22,31,5]),([w50,w6,w2,w19],[22,38,17,56,55,28,34,5,7,0]),([w86,w50,w6,w7],[38,1,12,22,31,5]),([w163,w6,w8,w2],[22,21,5,6,7,38,17,13])]
noncomputable def stop_G3x1:=[([w14,w6,w8,w7],[22,5,6,7,11,3,38]),([w32,w6,w40,w0],[7,22,6,18,5,13,34,15]),([w93,w6,w8,w7],[6,7,13,5,11,34,38,17]),([w14,w6,w61,w7],[15,5,6,7,11,3,38]),([w14,w6,w68,w7],[22,18,6,46,11,3,28]),([w133,w22,w4,w7],[22,6,20,18,34,15,17,5,28,51,50,46]),([w9,w102,w6,w8],[5,7,22,17,18,3,11,34,21]),([w95,w6,w8,w7],[22,5,18,38,3,11,7])]
noncomputable def stop_G3x2:=[([w185,w6,w0,w7],[22,38,17,46,34,56,5,25,68]),([w114,w6,w8,w7],[6,13,7,22,5,17,34,68]),([w10,w6,w8,w127],[13,6,11,5,22,32]),([w162,w8,w0,w7],[22,7,74,18,28]),([w112,w6,w8,w7],[34,5,6,17,7,31,38,3]),([w189,w6,w0,w7],[34,38,5,25,7,22,17,15,68]),([w44,w6,w18,w19],[71,38,17,13,46,22,55,3,32])]
noncomputable def stop_G3x3:=[([w200,w6,w0,w7],[38,5,1,15,56,25,51,7]),([w63,w6,w8,w7],[5,34,6,4,11,22,38,3]),([w203,w6,w0,w7],[34,38,25,20,22,5,17,56,32]),([w98,w6,w8,w7],[5,34,6,32,11,22,38,3]),([w44,w60,w0,w2],[38,25,17,20,13,22,55,46,0]),([w79,w6,w8,w7],[5,34,6,4,11,22,38,3]),([w202,w6,w0,w7],[34,5,38,25,22,7,17,56])]
noncomputable def stop_G3x4:=[([w167,w6,w4,w7],[18,22,32,51,34,52,38,28]),([w100,w6,w8,w7],[22,5,18,25,3,7,11]),([w10,w60,w8,w7],[13,6,5,34,22,17]),([w22,w60,w4,w2],[22,18,6,51,20,1,0]),([w25,w60,w8,w2],[5,3,6,17,18,11,13,0])]
noncomputable def stop_D3:=(BN (BN (BL stop_G3x0) (BL stop_G3x1)) (BN (BL stop_G3x2) (BN (BN (BL stop_G3x3) (BL stop_G3x4)) (BL []))))
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x1 : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x2 : K true stop_T stop_t 2 stop_D2 stop_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x3 : K true stop_T stop_t 2 stop_D2 stop_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x4 : K true stop_T stop_t 2 stop_D2 stop_G3x4 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN (LN (LL stop_B stop_W stop_I2 stop_C3x0) (LL stop_B stop_W stop_I2 stop_C3x1)) (LN (LL stop_B stop_W stop_I2 stop_C3x2) (LN (LN (LL stop_B stop_W stop_I2 stop_C3x3) (LL stop_B stop_W stop_I2 stop_C3x4)) levelEmpty)))
noncomputable def stop_G4x0:=[([w13,w6,w40,w0,w7],[1,7,6,5,11,13,34,25,18,0]),([w188,w6,w40,w0,w7],[85,5,25,34,22,3,15,56]),([w64,w3,w6,w40,w0],[7,4,15,3,6,5,18,38,37,17,51,49])]
noncomputable def stop_G4x1:=[([w32,w65,w6,w0,w2],[22,50,17,60,6,1,38,53,200,28,3,15,32,0]),([w10,w6,w29,w0,w7],[1,5,6,25,15,22,17,34,68,7]),([w10,w6,w84,w0,w7],[1,5,6,25,15,14,17,34,68,7]),([w10,w6,w61,w0,w7],[1,5,6,15,7,14,18,17,34,68,25,51,0]),([w10,w60,w4,w0,w7],[1,13,6,25,68,20,22,17,0]),([w10,w6,w121,w0,w7],[1,5,6,25,48,22,17,34,68,7]),([w10,w6,w68,w0,w7],[1,13,6,34,46,11,22,18,17,15,5,0]),([w111,w6,w8,w0,w7],[7,11,18,16,3,22,1,6,5,8,17,25]),([w34,w6,w8,w0,w7],[7,11,18,16,1,6,5,22,17,34,25,0])]
noncomputable def stop_G4x2:=[([w27,w32,w6,w4,w0],[20,6,50,18,74,14,17,9,32,28,0]),([w9,w32,w6,w4,w0],[88,20,22,9,6,18,1,17,11,21,32]),([w98,w6,w4,w0,w7],[18,34,1,25,6,23,22,13,20,48,68,32,0]),([w46,w44,w6,w0,w2],[38,3,17,14,20,85,50,25,22,28,55,34,32]),([w79,w6,w4,w0,w7],[18,34,1,25,6,20,22,13,41,16,68,32,0]),([w162,w3,w8,w0,w2],[22,4,7,2,74,3,28,0]),([w144,w1,w6,w8,w2],[6,13,5,7,4,3,9,32,51,17,22])]
noncomputable def stop_G4x3:=[([w39,w6,w8,w0,w7],[1,6,22,5,7,11,52,17,34,28,0]),([w32,w22,w6,w4,w2],[31,22,6,17,85,20,50,18,28,32,1]),([w63,w6,w4,w0,w7],[18,34,1,25,6,20,45,13,41,68,32,0]),([w10,w6,w8,w57,w7],[1,6,15,5,7,11,52,17,34,28,0]),([w1,w6,w67,w0,w7],[7,11,18,16,3,22,1,6,5,28,79,25]),([w44,w6,w18,w0,w7],[3,38,1,14,46,5,28,31,25,17,50,0]),([w1,w6,w213,w0,w7],[1,13,6,25,20,11,22,5]),([w1,w6,w208,w0,w7],[7,11,18,16,3,22,1,6,5,28,4,25]),([w1,w6,w210,w0,w7],[1,5,6,7,13,11,18,34,28,4]),([w81,w35,w6,w0,w2],[85,5,25,15,56,1,14])]
noncomputable def stop_G4x4:=[([w14,w10,w6,w8,w7],[1,6,15,5,11,7,18,34,22,32]),([w43,w14,w6,w4,w7],[6,20,1,18,13,25,8,22,32,34,68,0]),([w9,w17,w6,w8,w7],[5,7,12,22,2,3,34,21,38,18,0]),([w9,w1,w23,w8,w7],[5,18,3,42,7,15,4,26,9,6,1]),([w9,w1,w117,w8,w7],[5,18,3,42,7,2,26,9,22,53,38,4]),([w3,w33,w6,w2,w15],[22,4,15,38,2,12,17,56,55,28,7]),([w9,w3,w17,w6,w70],[5,4,12,22,15,2,55,38,6,21,49]),([w42,w3,w17,w6,w15],[4,2,17,55,22,15,38,13,6,21,49])]
noncomputable def stop_G4x5:=[([w9,w21,w6,w8,w7],[18,22,12,6,1,7,2,9,0]),([w9,w10,w6,w8,w7],[1,6,15,31,5,12,11,7,22,32]),([w9,w31,w6,w8,w7],[5,22,7,2,3,12,18,34,1,0]),([w9,w34,w6,w8,w7],[1,6,7,3,31,4,12,5,11,22]),([w14,w1,w23,w8,w7],[155,6,5,42,7,15,3,77,4,26,11]),([w3,w114,w6,w8,w2],[4,6,7,5,3,21,18,19,22,38,17,53,49,0])]
noncomputable def stop_G4x6:=[([w9,w5,w65,w1,w7],[3,24,22,60,19,1,46,12,34,50,0]),([w9,w5,w33,w1,w7],[3,5,24,22,4,19,1,7,0]),([w9,w5,w50,w1,w7],[3,5,24,22,4,19,1,7,0]),([w86,w5,w50,w1,w7],[3,5,24,22,4,19,1,7,0]),([w9,w1,w66,w8,w7],[22,12,3,5,7,18,4,26,9,63,1]),([w31,w3,w6,w26,w15],[4,3,15,2,38,55,79,13,6,49])]
noncomputable def stop_G4x7:=[([w25,w6,w4,w18,w19],[3,1,71,18,17,13,20,51,41,6,32,0]),([w9,w101,w3,w6,w8],[22,21,4,1,5,12,7,36,11,77])]
noncomputable def stop_G4x8:=[([w166,w6,w4,w0,w7],[22,31,6,13,18,1,85,20,5,17,32,0]),([w10,w6,w4,w0,w127],[1,13,6,25,11,20,22,23,0]),([w112,w6,w4,w0,w7],[34,18,6,25,17,20,31,0,85,15,48]),([w97,w6,w8,w2,w7],[22,5,6,1,31,18,7]),([w48,w6,w40,w0,w7],[1,5,6,25,56,3,22,4,13]),([w1,w116,w6,w8,w7],[13,6,7,11,18,5,12,34,4,3]),([w14,w5,w1,w8,w7],[5,24,3,22,4,11,63,6,7,53,77,0]),([w14,w5,w1,w68,w7],[42,3,22,60,11,12,34,5,28,63,6,46,53,77,0]),([w95,w5,w1,w8,w7],[5,24,3,22,4,19,7,63,38,11,0])]
noncomputable def stop_G4x9:=[([w32,w6,w8,w0,w2],[18,22,4,17,3,21,6,15,28,1,5,32]),([w58,w10,w8,w0,w7],[6,3,7,11,15,22,52,18,1,74,25]),([w10,w28,w6,w8,w7],[13,6,5,7,11,0,18,22,17,34]),([w10,w6,w216,w0,w7],[1,5,6,25,48,56,22,23]),([w149,w1,w6,w4,w7],[25,6,1,13,62,32,51,22]),([w3,w200,w6,w0,w2],[38,56,4,5,7,14,1,6,51,37,66,0]),([w3,w203,w6,w0,w2],[38,22,20,41,37,56,6,14,50,5,17,32,0]),([w63,w3,w6,w8,w2],[5,4,3,15,6,32,18,38,17,19,49,0]),([w3,w202,w6,w0,w2],[38,22,20,5,7,37,56,6,14,17,0])]
noncomputable def stop_G4x10:=[([w14,w6,w8,w7],[22,5,6,1,7,11,3,18,31,0]),([w9,w102,w5,w1,w8],[5,7,3,24,1,4,22,11,19,26,53,0]),([w17,w6,w56,w8,w2],[85,7,17,22,9,21])]
noncomputable def stop_G4x11:=[([w114,w6,w4,w0,w7],[1,13,6,25,11,20,22,0]),([w22,w6,w4,w18,w7],[22,18,1,13,6,3,31,5,17]),([w39,w22,w6,w4,w7],[1,6,22,31,20,18,17,5,28,51,50,0]),([w25,w60,w4,w0,w2],[18,3,20,25,17,6,0,11,1,13]),([w5,w65,w1,w2,w19],[22,3,19,24,60,65,6,17,38,55,28,34,46,0]),([w5,w50,w1,w2,w19],[22,3,24,19,4,5,6,17,38,55,28,34,7,0]),([w131,w156,w5,w1,w8],[5,2,3,22,7,18,26,17]),([w10,w6,w56,w8,w2],[5,13,6,16,15,0,22,18,17,7]),([w100,w3,w6,w8,w2],[5,4,22,7,19,3,15,18,38,17,25,49,0]),([w169,w3,w6,w8,w2],[5,4,15,3,28,12,2,38,79,17,49])]
noncomputable def stop_G4x12:=[([w39,w6,w4,w7,w19],[1,6,22,13,52,17,68,71,69,5,20,0]),([w38,w39,w6,w4,w7],[6,1,22,31,85,51,52,32]),([w32,w6,w4,w2,w19],[22,1,51,18,6,9,13,50,20,32,0]),([w157,w10,w6,w4,w0],[85,50,1,6,20,48,17,34,25,22,32,69,28]),([w44,w6,w0,w2,w19],[3,38,25,17,0,20,22,55,60,71,34,50,46]),([w1,w6,w8,w2,w127],[13,6,17,5,18,9,22,4,3,2,7,0]),([w201,w49,w6,w0,w2],[4,6,21,5,7,17,26,38,25,51,15]),([w14,w35,w6,w8,w2],[156,6,1,15,3,29,5,4]),([w93,w3,w6,w8,w2],[4,6,7,13,5,22,15,18,3,38,17,0]),([w196,w6,w56,w8,w2],[13,6,7,17,22,9,15,4])]
noncomputable def stop_G4x13:=[([w10,w6,w8,w7,w15],[1,6,34,4,11,15,22,17,28,0]),([w14,w6,w4,w69,w7],[22,18,1,6,13,34,31,32]),([w10,w6,w8,w7,w19],[1,6,34,0,22,17,68,71,5,28,7]),([w38,w10,w6,w8,w7],[1,6,34,31,11,22,32,0]),([w22,w6,w4,w2,w19],[22,1,18,51,6,9,20,0,50,60,62]),([w25,w6,w8,w2,w19],[3,71,18,17,1,0,11,65,5,6,28,32]),([w14,w3,w6,w8,w2],[5,4,22,6,7,3,15,18,38,17,19,49,0]),([w14,w3,w6,w61,w2],[5,4,15,3,6,7,18,38,17,19,49,0]),([w3,w10,w6,w8,w126],[4,6,13,3,15,17,12,5,22,32,0]),([w95,w3,w6,w8,w2],[5,4,22,36,6,15,3,7,38,49,0])]
noncomputable def stop_G4x14:=[([w14,w1,w6,w8,w7],[5,1,6,7,12,16,4,3,22,11]),([w43,w10,w6,w8,w7],[7,11,18,13,6,5,15,25,52,17,0]),([w9,w25,w6,w8,w7],[5,3,31,6,12,18,1,0,7]),([w92,w1,w6,w8,w7],[5,1,6,7,12,9,4,3,22,11]),([w9,w1,w36,w8,w7],[22,12,3,5,7,18,4,26,9,6,1]),([w63,w5,w1,w8,w7],[5,24,3,15,4,11,63,6,20,53,77,0]),([w9,w1,w6,w119,w8],[5,7,1,6,12,11,4,2,15])]
noncomputable def stop_G4x15:=[([w133,w6,w4,w0,w7],[6,8,20,11,13,1,22,38,0]),([w58,w10,w81,w0,w7],[85,25,5,7,6,34,14])]
noncomputable def stop_G4x16:=[([w9,w13,w6,w8,w7],[5,1,6,7,12,22,9,21,18,32,2]),([w9,w20,w6,w4,w7],[22,6,2,20,21,1,13,38,0]),([w9,w24,w6,w8,w7],[15,6,1,31,5,12,3,0,38,7]),([w9,w22,w6,w4,w7],[18,12,22,31,6,1,20,13,65,32,0]),([w86,w22,w6,w4,w7],[22,31,6,20,1,18,13,12,85,32,0]),([w102,w6,w8,w0,w2],[18,22,4,17,3,21,34,28,1,75,5,0]),([w98,w5,w1,w8,w7],[5,24,3,34,32,35,11,53,56,0]),([w79,w5,w1,w8,w7],[5,24,3,34,4,11,63,6,20,53,56,0]),([w174,w1,w6,w8,w2],[5,6,13,7,4,3,9,32,17,22])]
noncomputable def stop_G4x17:=[([w9,w52,w6,w0,w7],[38,3,2,46,1,25,12,34,13,14,0]),([w9,w44,w6,w0,w7],[38,3,46,1,25,31,12,13,85,14,32,0]),([w87,w1,w6,w8,w7],[13,7,6,5,12,4,11,9,22]),([w9,w1,w6,w61,w7],[5,1,6,7,12,3,4,9,15,2]),([w42,w17,w6,w0,w7],[7,2,12,1,22,34,38,13,21,25,75]),([w9,w53,w6,w8,w7],[3,31,6,7,1,18,5,12,50,4,0]),([w9,w110,w6,w0,w7],[38,3,7,2,1,25,12,34,5,14,0]),([w9,w1,w6,w68,w7],[12,6,1,13,46,60,2,22]),([w100,w5,w1,w8,w7],[5,24,3,22,4,11,25,37,7,53,77,0]),([w9,w1,w118,w8,w7],[5,3,12,18,31,2,7,26,9])]
noncomputable def stop_G4x18:=[([w9,w32,w6,w4,w7],[12,22,31,6,1,18,0,17,50,20]),([w14,w28,w6,w4,w7],[18,1,6,13,20,11,25,34,32]),([w46,w14,w6,w4,w7],[34,6,22,32,11,0,25,20,38,28]),([w161,w6,w4,w0,w7],[6,25,11,20,18,14,34,8,41,22,52,5,0]),([w167,w5,w1,w4,w7],[19,22,3,32,51,35,34,12,18,5,28,0]),([w79,w5,w13,w4,w7],[22,3,34,51,42,14,17,25,63,6,20,53,56,32,4,60])]
noncomputable def stop_G4x19:=[([w65,w6,w0,w2,w7],[22,38,31,1,13,0,5,12,60,17]),([w33,w6,w0,w2,w7],[22,31,38,1,5,25,12,2,4,7,0]),([w50,w6,w0,w2,w7],[22,31,38,1,5,0,25,12,4,7]),([w1,w6,w8,w124,w7],[13,6,5,7,12,4,9,22,3,2]),([w1,w60,w8,w2,w7],[5,18,13,6,3,0,22,12,2,17]),([w3,w113,w6,w8,w2],[5,3,4,15,6,12,7,29,19,22,38])]
noncomputable def stop_G4x20:=[([w14,w6,w4,w0,w7],[22,1,11,20,34,18,38,13,25,0]),([w14,w6,w8,w2,w7],[22,5,6,1,31,18,7]),([w14,w6,w8,w0,w7],[22,7,11,34,1,6,5,25]),([w94,w6,w8,w0,w7],[22,7,11,3,88]),([w3,w191,w6,w0,w2],[38,3,4,15,5,12,7,6,25,22,28]),([w1,w6,w207,w8,w2],[5,13,6,11,17,4,2,15]),([w193,w6,w0,w41,w2],[3,38,25,20,41,22,12,5,60,34,50])]
noncomputable def stop_G4x21:=[([w155,w1,w6,w0,w7],[7,6,1,13,25,4,11,5,22]),([w27,w3,w135,w6,w0],[20,38,17,22,46,3,12,68,6,14,51,50,55,5,28]),([w9,w3,w33,w6,w2],[2,1,38,4,22,21,17,7,0]),([w78,w3,w1,w6,w8],[5,4,49,55,12,3,9,29,18,22]),([w9,w106,w1,w6,w8],[5,7,6,1,12,3,9,4,22])]
noncomputable def stop_G4x22:=[([w10,w81,w6,w0,w7],[1,5,6,25,15,56,22,23]),([w93,w6,w4,w0,w7],[6,11,20,14,18,25,0,34,8,85,22,52]),([w5,w112,w1,w8,w7],[3,5,24,34,4,17,63,6,7,53,56,0]),([w22,w6,w4,w41,w2],[22,18,20,41,6,12,14,21,5,50,9,60])]
noncomputable def stop_G4x23:=[([w54,w6,w8,w0,w7],[34,1,6,5,22,4,11,18,7,25,0]),([w109,w6,w8,w0,w7],[22,7,11,3,0,38,17,28]),([w20,w6,w8,w2,w7],[22,5,6,18,31,1,7]),([w22,w6,w8,w2,w7],[22,5,6,18,31,1,7]),([w76,w6,w8,w0,w7],[22,3,11,4,18,1,38,5,7,25,0]),([w3,w20,w6,w29,w2],[5,22,4,15,6,12,7,25,30,21,38]),([w168,w3,w6,w0,w2],[38,15,3,5,17,2,4,13,7,12,49]),([w9,w3,w76,w6,w8],[2,22,21,38,4,7,36,5,17,11])]
noncomputable def stop_G4x24:=[([w10,w6,w40,w0,w7],[1,5,6,25,15,56,22,23]),([w33,w20,w6,w2,w7],[22,21,2,4,12,38,6,1,5,7,0]),([w9,w48,w6,w8,w7],[5,1,6,12,3,31,22,4]),([w50,w22,w6,w2,w7],[22,31,6,1,5,0,38,12,4,7]),([w31,w6,w26,w0,w7],[22,3,2,7,18,1,13,25,17])]
noncomputable def stop_G4x25:=[([w5,w185,w1,w0,w7],[22,3,13,60,17,27,24,63,38,34,46,0]),([w5,w189,w1,w0,w7],[34,3,5,4,24,17,63,25,7,22,28,15,0]),([w5,w44,w1,w18,w19],[71,3,10,17,50,46,63,25,22,55,60,74,32,0]),([w163,w6,w4,w0,w2],[22,18,25,20,6,21,41,53,46,32,0])]
noncomputable def stop_D4:=(BN (BN (BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BL stop_G4x3))) (BN (BL stop_G4x4) (BN (BN (BL stop_G4x5) (BL stop_G4x6)) (BL stop_G4x7)))) (BN (BL stop_G4x8) (BN (BN (BL stop_G4x9) (BL stop_G4x10)) (BL stop_G4x11)))) (BN (BN (BN (BL stop_G4x12) (BL stop_G4x13)) (BN (BN (BL stop_G4x14) (BN (BL stop_G4x15) (BL stop_G4x16))) (BN (BL stop_G4x17) (BL stop_G4x18)))) (BN (BN (BN (BN (BL stop_G4x19) (BL stop_G4x20)) (BL stop_G4x21)) (BN (BN (BL stop_G4x22) (BL stop_G4x23)) (BL stop_G4x24))) (BL stop_G4x25))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x7 : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x8 : K true stop_T stop_t 3 stop_D3 stop_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x9 : K true stop_T stop_t 3 stop_D3 stop_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x10 : K true stop_T stop_t 3 stop_D3 stop_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x11 : K true stop_T stop_t 3 stop_D3 stop_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x12 : K true stop_T stop_t 3 stop_D3 stop_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x13 : K true stop_T stop_t 3 stop_D3 stop_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x14 : K true stop_T stop_t 3 stop_D3 stop_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x15 : K true stop_T stop_t 3 stop_D3 stop_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x16 : K true stop_T stop_t 3 stop_D3 stop_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x17 : K true stop_T stop_t 3 stop_D3 stop_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x18 : K true stop_T stop_t 3 stop_D3 stop_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x19 : K true stop_T stop_t 3 stop_D3 stop_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x20 : K true stop_T stop_t 3 stop_D3 stop_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x21 : K true stop_T stop_t 3 stop_D3 stop_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x22 : K true stop_T stop_t 3 stop_D3 stop_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x23 : K true stop_T stop_t 3 stop_D3 stop_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x24 : K true stop_T stop_t 3 stop_D3 stop_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x25 : K true stop_T stop_t 3 stop_D3 stop_G4x25 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LL stop_B stop_W stop_I3 stop_C4x3))) (LN (LL stop_B stop_W stop_I3 stop_C4x4) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LL stop_B stop_W stop_I3 stop_C4x6)) (LL stop_B stop_W stop_I3 stop_C4x7)))) (LN (LL stop_B stop_W stop_I3 stop_C4x8) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x9) (LL stop_B stop_W stop_I3 stop_C4x10)) (LL stop_B stop_W stop_I3 stop_C4x11)))) (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x12) (LL stop_B stop_W stop_I3 stop_C4x13)) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x14) (LN (LL stop_B stop_W stop_I3 stop_C4x15) (LL stop_B stop_W stop_I3 stop_C4x16))) (LN (LL stop_B stop_W stop_I3 stop_C4x17) (LL stop_B stop_W stop_I3 stop_C4x18)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x19) (LL stop_B stop_W stop_I3 stop_C4x20)) (LL stop_B stop_W stop_I3 stop_C4x21)) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x22) (LL stop_B stop_W stop_I3 stop_C4x23)) (LL stop_B stop_W stop_I3 stop_C4x24))) (LL stop_B stop_W stop_I3 stop_C4x25))))
noncomputable def stop_G5x0:=[([w27,w48,w6,w4,w0,w7],[6,25,86,12,59,11,8,26,14,20,3,13,0]),([w25,w6,w8,w0,w2,w7],[3,31,5,1,18,6,0,12,116,59,16,25,4,17]),([w9,w1,w28,w6,w4,w7],[12,6,1,13,20,129,2,18,3,25,32]),([w14,w5,w10,w1,w8,w7],[1,19,3,8,11,5,4,155,0,24,7,14,32]),([w27,w1,w6,w4,w0,w41],[6,25,20,11,18,12,1,66,23,41,9,22,5])]
noncomputable def stop_G5x1:=[([w9,w48,w6,w4,w0,w7],[6,1,25,12,86,3,41,2,9,14,20,16,0]),([w9,w46,w1,w6,w4,w7],[6,1,18,3,12,13,25,62,0,86,16,20,14,32,2]),([w1,w36,w8,w0,w2,w7],[15,26,18,4,12,2,9,16,6,20,25,1,5,7,0]),([w174,w1,w6,w4,w0,w2],[20,6,23,13,1,37,3,9,36,29,17,14,41,0]),([w9,w3,w5,w17,w1,w70],[5,24,4,9,22,15,44,19,2,20,32,7,38,49,0]),([w42,w3,w5,w17,w1,w15],[4,9,17,55,2,22,75,32,5,13,20,44,63,38,49,0])]
noncomputable def stop_G5x2:=[([w13,w6,w8,w0,w2,w7],[1,6,12,4,15,5,0,18,3,2,21,8,13,7]),([w10,w6,w8,w0,w7],[1,6,5,0,34,85,11,7,18,15,118,3,31]),([w20,w6,w4,w0,w2,w7],[88,14,20,2,21,6,12,0,18,86,17]),([w24,w6,w8,w0,w2,w7],[15,3,5,1,6,0,18,130,31,25,12,2,4,17]),([w22,w6,w4,w0,w2,w7],[85,3,20,31,0,12,6,18,86,14,1,65]),([w34,w6,w4,w0,w7],[88,20,25,16,1,13,11,6,31,0,18,14,85,5]),([w32,w5,w22,w1,w4,w2],[3,14,24,10,33,27,65,85,50,1,19,6,17,28,32,48,0]),([w9,w5,w17,w1,w8,w7],[89,5,26,24,4,2,0,15,96,7,19]),([w131,w5,w1,w26,w8,w7],[3,34,18,26,2,7,5,24,1,28,4,19,0]),([w9,w1,w6,w119,w4,w0],[6,20,86,2,12,25,1,11,14,47,9,0])]
noncomputable def stop_G5x3:=[([w5,w112,w1,w4,w0,w7],[3,42,34,57,40,10,19,0,85,6,25,18,15,48]),([w59,w1,w51,w0,w7],[87,86,44,10,28,35,4,14,3,18,11,12]),([w3,w13,w201,w6,w0,w2],[85,12,7,4,26,15,6,51,21,1,0]),([w63,w3,w5,w1,w8,w2],[5,2,1,9,32,15,4,11,8,3,0,28,6,53])]
noncomputable def stop_G5x4:=[([w14,w6,w4,w0,w2,w7],[14,1,86,6,25,18,20,2,3,41,0]),([w10,w6,w4,w0,w7,w15],[88,45,20,11,1,34,0,6,25,14,17]),([w1,w6,w61,w0,w2,w7],[1,5,6,18,9,12,4,2,13,0,15,8,3,7]),([w1,w6,w29,w0,w2,w7],[1,5,6,25,16,18,9,4,2,15,12,7,0]),([w1,w6,w121,w0,w2,w7],[1,5,6,25,16,18,9,4,2,14,12,7,0]),([w1,w6,w68,w0,w2,w7],[1,13,6,18,9,8,12,60,2,0,15,3,17]),([w1,w118,w8,w0,w2,w7],[3,18,31,5,1,6,8,9,2,4,25,12,65,7,0]),([w3,w1,w28,w6,w29,w2],[4,6,13,12,7,5,37,16,47,29,18,15,3]),([w1,w6,w8,w138,w0,w2],[4,7,2,12,26,18,9,5,22,1,6,8,16,25]),([w100,w3,w5,w1,w8,w2],[5,2,7,9,22,4,8,3,0,10,28,17,70,37,53,56,15,55,49]),([w169,w3,w5,w1,w8,w2],[5,2,28,11,9,22,4,24,26,8,1,49,0])]
noncomputable def stop_G5x5:=[([w1,w6,w4,w0,w124,w7],[1,13,6,25,12,20,2,86,14,9,3,0]),([w1,w60,w4,w0,w2,w7],[3,18,1,13,25,6,0,12,2,14,9,20,17]),([w25,w5,w1,w4,w18,w19],[87,35,1,51,71,50,3,13,0,10,65,20,32])]
noncomputable def stop_G5x6:=[([w39,w6,w4,w0,w7],[88,14,8,20,11,0,1,31,6,13,52,25,17]),([w32,w6,w4,w0,w2,w7],[3,86,6,18,13,31,0,1,85,12,14,5,50,17]),([w10,w6,w4,w0,w7,w19],[1,48,6,25,0,31,85,14,18,17,51,11,13,20]),([w1,w28,w6,w56,w8,w2],[13,6,7,17,119,4,18,16,47,59,9,5])]
noncomputable def stop_G5x7:=[([w1,w6,w51,w0,w7],[85,88,28,26,25,11,86,16,4,34,35,6,0]),([w1,w6,w40,w0,w7],[85,5,25,1,11,0,26,18,7,16,34,3,35]),([w9,w21,w5,w1,w8,w7],[24,3,19,1,7,2,15,16,0,5,12,69,18,4]),([w9,w5,w10,w1,w8,w7],[3,1,19,5,21,7,4,0,9,24,34,11,96,18,32]),([w5,w39,w22,w1,w4,w7],[3,1,27,10,14,23,13,87,31,42,12,6,20,17,51,0]),([w9,w31,w5,w1,w8,w7],[5,3,7,24,2,26,15,88,0,18,19,38,4]),([w9,w5,w34,w1,w8,w7],[3,1,19,7,4,5,21,0,9,24,34,11,96,18]),([w9,w101,w3,w5,w1,w8],[4,9,22,49,26,1,7,90,5,24,11,15,0])]
noncomputable def stop_G5x8:=[([w27,w1,w137,w4,w0,w7],[85,8,18,25,6,1,35,3,13,11]),([w148,w1,w6,w4,w0,w7],[6,86,8,20,11,13,12,52,26,3,0]),([w14,w3,w6,w4,w0,w2],[20,14,6,41,3,11,1,19,0,18,29,13,25]),([w64,w3,w6,w8,w0,w2],[4,15,3,6,5,85,36,12,2,7,17,28,1,32]),([w14,w3,w6,w8,w0,w2],[4,15,3,7,11,2,38,6,1,5,37,0]),([w43,w3,w10,w6,w8,w2],[4,7,2,11,36,13,6,0,5,15,28,18,52,17]),([w94,w3,w6,w8,w0,w2],[4,15,3,7,11,2,88,0]),([w1,w82,w6,w8,w0,w2],[7,4,2,17,3,29,16,22,1,6,5,8,9,25])]
noncomputable def stop_G5x9:=[([w9,w1,w6,w4,w69,w7],[12,6,1,13,18,16,25,20,14,86,41,3,35,32]),([w166,w5,w1,w4,w0,w7],[3,34,10,13,42,57,85,27,31,1,0,23,6,17,14,32]),([w46,w5,w44,w1,w0,w2],[3,53,17,10,14,16,85,50,60,19,46,63,24,38,28,55,32,0]),([w9,w24,w3,w6,w8,w2],[2,15,1,6,3,0,5,4,21,17,18,29,38,7,32]),([w1,w6,w56,w8,w0,w2],[85,7,17,1,119,9,18,16,59])]
noncomputable def stop_G5x10:=[([w97,w5,w1,w8,w2,w7],[87,1,8,15,19,5,4,3,24,12,20,59,7,0]),([w5,w22,w1,w4,w18,w7],[87,1,27,31,3,13,6,24,12,23,20,10,17,0])]
noncomputable def stop_G5x11:=[([w154,w5,w1,w0,w7],[88,87,1,44,42,4,18,34,19,7,5,13]),([w27,w64,w3,w6,w4,w0],[20,6,8,74,14,17,85,0,41,12,21,32,18,37,60,51,28]),([w9,w64,w3,w6,w4,w0],[3,6,20,21,32,1,41,49,11,17,12,13,18,38,37,14]),([w196,w6,w56,w4,w0,w2],[1,13,6,25,41,17,54,9,14,20,0])]
noncomputable def stop_G5x12:=[([w32,w5,w65,w1,w0,w2],[3,15,50,24,60,10,27,1,0,20,4,53,192,63,17,28,14,32]),([w1,w35,w6,w8,w0,w2],[7,4,2,12,3,29,16,15,1,6,5,8,9,25]),([w14,w35,w6,w4,w0,w2],[20,14,6,11,2,41,3,1,0,13,25]),([w24,w3,w6,w29,w0,w2],[4,15,3,6,5,36,12,23,0,29,7,30,25,28]),([w1,w6,w8,w0,w41,w2],[4,7,2,12,16,9,18,22,1,6,5,8,25])]
noncomputable def stop_G5x13:=[([w38,w1,w6,w4,w18,w7],[1,6,18,9,35,91,25,8,13,14,41,20,3,0]),([w10,w1,w23,w8,w0,w7],[1,6,5,117,7,8,4,18,42,17,3,25,11,0]),([w93,w3,w6,w4,w0,w2],[20,6,41,52,19,85,0,14,18,3,8,17,60,25,15,48,46,32]),([w43,w3,w17,w6,w8,w2],[85,12,7,4,2,3,15,29,21,53,68]),([w1,w6,w119,w8,w0,w2],[4,11,2,18,47,9,12,1,5,6,15,8,25,0]),([w9,w3,w5,w1,w217,w2],[89,5,32,3,38,1,21,9,2,4,6,15])]
noncomputable def stop_G5x14:=[([w25,w6,w4,w0,w2,w19],[3,6,18,25,0,17,20,1,14,11,59,71,9,60,50,23]),([w27,w1,w6,w8,w0,w7],[4,11,18,12,6,5,1,0,116,9,14,8,16,3,25]),([w9,w5,w1,w73,w7],[86,24,19,4,1,3,35,18,8,31,2,42,62]),([w152,w5,w1,w8,w0,w7],[3,7,24,18,11,5,8,1,4,12,34,87,291,26,38,28]),([w9,w5,w1,w68,w7],[293,42,18,19,46,1,31,13,3,2,35,8,60,0]),([w3,w10,w6,w4,w0,w126],[20,6,19,1,13,3,41,0,17,12,34,25,14,23,48]),([w3,w10,w6,w8,w2,w15],[4,3,15,6,1,2,0,29,18,11,14,17,28,7])]
noncomputable def stop_G5x15:=[([w30,w1,w6,w8,w0,w7],[7,6,5,1,8,4,11,117,12,14,16,3,25,0]),([w87,w1,w6,w4,w0,w7],[6,20,11,18,13,12,1,25,0,86,9,8,85,14]),([w42,w1,w6,w8,w0,w7],[7,2,18,3,16,88,12,0,9,34,38,5,8,4]),([w9,w1,w6,w8,w0,w7],[7,2,18,3,12,16,0,6,1,9,5,15,4,25]),([w9,w1,w6,w8,w2,w7],[1,6,5,3,18,9,2,4,0,8,12,15,7]),([w9,w53,w6,w4,w0,w7],[3,6,2,20,18,86,21,1,0,16,41,25]),([w9,w1,w118,w4,w0,w7],[86,6,12,25,3,1,2,40,18,31,9,16,0]),([w9,w3,w182,w1,w8,w2],[89,5,7,3,39,1,6,21,9])]
noncomputable def stop_G5x16:=[([w133,w3,w6,w4,w0,w2],[6,8,41,20,2,11,13,1,0,3,38]),([w58,w35,w6,w4,w0,w2],[85,8,25,6,14,1,3,2,13,11,0])]
noncomputable def stop_G5x17:=[([w1,w28,w6,w8,w2,w7],[13,6,5,18,12,4,2,0,8,15,3,47,16,7]),([w1,w6,w216,w0,w2,w7],[1,5,6,25,9,18,12,4,2,56,13,3,7,0]),([w32,w5,w1,w8,w0,w2],[87,4,15,1,3,50,24,20,2,6,5,17,10,28,32,0]),([w5,w10,w1,w29,w0,w7],[3,5,1,19,10,34,4,7,42,12,6,25,18,17,0]),([w5,w10,w1,w84,w0,w7],[3,5,1,19,10,34,4,7,42,12,6,25,18,17,0]),([w5,w10,w1,w121,w0,w7],[3,5,1,19,10,34,4,7,42,12,6,25,18,17,0]),([w5,w10,w1,w68,w0,w7],[3,13,1,10,34,60,42,27,46,0,12,6,18,17,15,11]),([w5,w111,w1,w8,w0,w7],[3,4,11,42,21,8,5,1,10,12,6,7,18,19,0]),([w5,w34,w1,w8,w0,w7],[3,4,11,42,34,16,1,10,5,0,12,7,18,69,19]),([w153,w3,w1,w28,w8,w2],[85,12,7,4,47,9,13,29,18,51]),([w27,w9,w3,w1,w6,w8],[5,4,2,6,11,1,7,32,8,9,49,22]),([w31,w3,w6,w8,w2,w15],[4,22,2,17,3,11,88,15,6,12,7,0])]
noncomputable def stop_G5x18:=[([w9,w13,w6,w4,w0,w7],[88,14,20,2,18,9,6,1,0,12,21,25]),([w9,w24,w6,w4,w0,w7],[3,6,2,20,45,0,25,12,18,21,1,13,41]),([w1,w6,w4,w0,w2,w127],[1,13,6,25,18,9,17,20,2,0,14,3,23]),([w9,w32,w5,w1,w4,w0],[88,23,32,16,17,14,1,10,11,3,24,20,19,0]),([w14,w5,w1,w8,w7],[155,5,19,7,24,1,15,16,31,11,3,21,4,0,35]),([w98,w5,w1,w4,w0,w7],[42,3,34,10,19,23,1,35,0,12,18,13,40,25,48,68,32]),([w79,w5,w1,w4,w0,w7],[42,3,34,10,19,23,1,0,12,18,13,40,6,25,20,68,32]),([w3,w17,w6,w8,w2,w15],[4,22,12,2,11,15,3,0,29,18,21,38,55,13,7])]
noncomputable def stop_G5x19:=[([w27,w13,w6,w4,w0,w7],[6,20,11,12,86,13,27,0,18,52,25,14,3]),([w3,w1,w206,w6,w8,w2],[4,12,13,6,11,2,5,8,15,3,0]),([w161,w3,w6,w4,w0,w2],[20,6,37,23,36,22,14,0,29,3,8,41,60,19,52,48,5,46,32])]
noncomputable def stop_G5x20:=[([w14,w1,w6,w4,w0,w7],[6,86,20,11,12,25,16,3,1,34,0]),([w43,w10,w6,w4,w0,w7],[85,6,11,20,18,0,1,13,86,48,52]),([w9,w25,w6,w4,w0,w7],[3,6,31,25,12,0,18,1,85,13,41,16,20,32]),([w1,w6,w4,w18,w7,w19],[1,6,18,9,13,8,0,25,51,14,3,35,17,20])]
noncomputable def stop_G5x21:=[([w92,w1,w6,w4,w0,w7],[6,86,20,11,12,25,9,16,1,34,0]),([w9,w1,w36,w4,w0,w7],[86,6,23,12,25,3,1,2,18,9,14,16,20,0]),([w5,w39,w1,w8,w0,w7],[3,34,4,1,10,8,5,7,0,42,12,6,18,17,28,11]),([w63,w5,w1,w4,w0,w7],[42,3,34,10,19,23,1,45,0,12,13,40,6,25,20,68,32]),([w5,w10,w1,w8,w57,w7],[3,34,4,1,19,8,5,7,0,42,12,18,17,28,11]),([w5,w44,w1,w18,w0,w7],[3,53,10,13,1,23,24,27,46,0,63,12,52,14,19,17]),([w27,w9,w3,w13,w6,w4],[27,20,6,2,37,66,1,62,32,9,46,85,18,52])]
noncomputable def stop_G5x22:=[([w59,w10,w4,w0,w7],[87,86,44,10,8,31,14,18,30,11,20,3,17]),([w156,w5,w1,w26,w8,w0],[34,26,18,3,4,2,8,5,24,75,28,0]),([w9,w3,w52,w6,w0,w2],[20,38,3,2,1,21,37,46,0,13,17,14,32]),([w155,w3,w1,w6,w0,w2],[4,7,6,1,19,13,3,47,23,5,29,18,25,22,0]),([w42,w3,w17,w6,w0,w2],[4,7,2,22,38,85,1,5,0,13,17,6,21,37,75,3,15]),([w165,w6,w4,w0,w41,w2],[86,22,25,6,26,18,20,0,12,5,60,50,17]),([w9,w3,w110,w6,w0,w2],[20,38,3,2,1,21,37,7,0,5,17,14,32])]
noncomputable def stop_G5x23:=[([w32,w6,w4,w0,w2],[88,14,18,50,31,6,0,17,20,2,1,13,189,32]),([w58,w10,w4,w0,w7],[88,85,25,8,6,34,20,11,1,48,0,31,14,52]),([w48,w6,w8,w0,w2,w7],[1,6,5,12,16,31,130,0,15,18,4,25,2,65]),([w87,w3,w1,w6,w8,w2],[4,6,13,7,5,85,3,47,32,0,9,17,29,18,15]),([w9,w3,w1,w6,w61,w2],[4,6,1,5,7,3,9,8,32,51,17,29,18,15,0]),([w9,w3,w53,w6,w8,w2],[4,3,6,21,1,7,2,32,0,5,17,29,18,38])]
noncomputable def stop_G5x24:=[([w21,w6,w4,w18,w0,w7],[14,1,3,20,2,6,86,18,8,28,25,17]),([w5,w1,w67,w51,w0,w7],[88,4,26,34,18,28,11,3,27,20,24]),([w3,w1,w6,w8,w2,w124],[4,6,13,2,7,5,3,9,32,8,14,17,0]),([w3,w1,w6,w268,w0,w2],[4,30,12,5,2,1,11,28,3,6,22,16,85,49]),([w1,w6,w207,w4,w0,w2],[20,1,13,25,6,11,17,2,14,0]),([w3,w1,w23,w8,w2,w15],[4,9,36,15,2,26,17,6,42,8,5,55,28,7]),([w31,w3,w5,w1,w26,w15],[4,3,2,11,17,22,26,32,5,53,13,9,24,49,0])]
noncomputable def stop_G5x25:=[([w1,w49,w6,w8,w0,w2],[85,7,17,1,3,5,9,59,18,15,16]),([w14,w3,w28,w6,w4,w2],[20,36,1,6,13,41,37,54,19,14,3,32,48,0]),([w3,w113,w6,w4,w0,w2],[86,3,6,20,19,36,45,0,18,60,25,12,17,14]),([w3,w1,w6,w209,w0,w2],[4,30,12,5,2,7,1,28,3,9,6,53,16]),([w3,w197,w6,w8,w0,w2],[4,12,7,3,15,36,85,2,22,37]),([w106,w1,w6,w8,w0,w2],[4,12,2,3,36,16,11,6,1,5,22,8,28,0])]
noncomputable def stop_G5x26:=[([w38,w10,w6,w4,w0,w7],[6,1,34,25,31,0,13,11,14,18,23,48,20,50]),([w13,w49,w6,w8,w0,w2],[7,85,17,3,15,1,6,21,4,2]),([w14,w3,w1,w6,w8,w2],[5,2,1,6,7,4,8,16,32,9,17,15,0]),([w58,w3,w10,w81,w0,w2],[4,85,5,37,6,7,26,14,15,52,30,0]),([w3,w10,w6,w40,w0,w2],[4,6,5,1,37,3,15,29,18,7,14,23,0]),([w9,w3,w1,w36,w8,w2],[2,22,3,1,6,9,4,7,5,73,17,36,15,0]),([w3,w1,w66,w8,w2,w15],[22,4,9,63,15,26,2,12,36,17,8,5,55,13,7])]
noncomputable def stop_G5x27:=[([w142,w10,w6,w4,w0,w7],[85,8,25,6,1,31,14,48,34,11,0]),([w3,w33,w20,w6,w0,w2],[4,12,2,7,15,21,88,3]),([w92,w3,w1,w6,w8,w2],[5,2,1,6,7,4,11,8,32,3,9,15,0]),([w1,w49,w36,w8,w0,w2],[22,4,7,29,17,9,16,2,25])]
noncomputable def stop_G5x28:=[([w1,w6,w26,w8,w0,w7],[18,26,7,2,3,5,107,0,34,12,1,8,4,16,17,28]),([w3,w257,w6,w4,w0,w2],[20,6,12,13,1,11,3,14,36,29,51,21,37,5,32]),([w3,w10,w81,w6,w0,w2],[85,37,5,4,56,15,0,6,14,1,26])]
noncomputable def stop_G5x29:=[([w9,w3,w13,w6,w8,w2],[2,1,6,5,7,4,36,15,85,9,17,18,21,32,3,0]),([w9,w3,w20,w6,w4,w2],[20,3,6,21,1,2,62,37,0,13,17,32]),([w3,w54,w6,w8,w0,w2],[4,3,15,36,11,2,6,1,5,0,18,14,7,28,62]),([w9,w3,w54,w6,w4,w0],[20,3,6,2,41,14,21,37,62,17,11,55,13,29,38]),([w3,w109,w6,w8,w0,w2],[4,3,15,7,2,11,0,29,18,38,17,28]),([w3,w20,w6,w8,w0,w2],[85,12,3,7,15,4,2,21]),([w3,w76,w6,w8,w0,w2],[4,22,6,1,5,15,0,11,36,18,2,7,3,28]),([w31,w3,w6,w26,w0,w2],[4,22,3,7,2,38,36,1,0,13,15,6,37,17,5]),([w1,w6,w266,w8,w0,w2],[4,7,2,17,26,18,9,5,22,1,6,8,16,25]),([w3,w5,w33,w1,w2,w15],[4,9,22,44,15,24,2,17,20,19,8,5,38,55,28,7,0]),([w78,w3,w5,w1,w8],[296,61,39,5,49,24,15,2,3,55,26,4,22,9,0]),([w9,w106,w5,w1,w8],[297,7,5,39,24,44,1,3,22,2,26,21,4,9,0])]
noncomputable def stop_G5x30:=[([w27,w10,w6,w4,w0,w7],[85,8,25,6,1,11,13,34,14,0]),([w1,w6,w8,w2,w7,w19],[1,6,18,9,0,12,2,5,151,15,8,3,35,28,17]),([w5,w1,w215,w0,w7],[87,86,28,24,19,23,42,34,18,35,3,11,40]),([w5,w65,w1,w0,w2,w7],[15,3,13,10,1,24,60,0,27,63,12,20,53,14,59,17]),([w5,w1,w214,w0,w7],[85,87,5,35,56,19,18,3]),([w5,w1,w67,w0,w7],[87,290,7,18,15,88,11,16,3,24,4,28,0]),([w5,w33,w1,w0,w2,w7],[15,3,8,1,10,24,4,5,2,0,63,12,20,28,14,7]),([w9,w5,w52,w1,w0,w7],[3,10,14,2,46,24,19,1,0,12,34,13,63,25,77,64]),([w5,w50,w1,w0,w2,w7],[15,3,8,10,1,24,4,0,5,63,12,20,28,14,59,7]),([w9,w5,w44,w1,w0,w7],[3,10,14,23,24,19,1,46,53,0,12,13,85,63,25,32]),([w42,w5,w17,w1,w0,w7],[3,4,24,1,34,8,10,5,7,12,13,63,38,19,75,2,0]),([w5,w1,w211,w0,w7],[87,86,28,24,4,42,34,18,16,11,3,40,13,27]),([w9,w5,w110,w1,w0,w7],[3,10,14,7,2,21,24,19,0,12,1,5,63,25,64])]
noncomputable def stop_G5x31:=[([w9,w21,w6,w4,w0,w7],[3,6,2,20,1,14,86,12,0,9,25]),([w9,w10,w6,w4,w0,w7],[6,1,25,3,20,2,86,21,12,14,23,48,0]),([w9,w34,w6,w4,w0,w7],[6,20,2,1,25,3,86,21,12,14,16,0]),([w14,w1,w23,w4,w0,w7],[34,3,6,11,40,16,48,1,0,13,64,25]),([w9,w3,w1,w6,w8,w70],[5,2,4,12,3,47,19,7,32,9,22,38,49,0]),([w42,w3,w1,w6,w8,w15],[4,2,3,47,17,11,88,6,5,32,22,38,0])]
noncomputable def stop_G5x32:=[([w46,w10,w6,w4,w0,w7],[6,34,18,48,1,13,85,31,0,86,25,20,14,17,5,11,50]),([w1,w6,w8,w2,w7,w15],[1,6,18,9,4,2,12,5,15,8,3,47,28,17,107,0]),([w3,w52,w6,w0,w2,w15],[88,3,20,2,38,45,12,0,19,17,55,46]),([w9,w3,w1,w77,w6,w8],[2,1,6,4,5,7,8,11,32,17,15,3,0]),([w3,w17,w6,w0,w2,w70],[4,22,12,2,55,5,15,0,38,6,21,37,3,1,13,7]),([w3,w1,w23,w84,w0,w2],[4,9,6,5,7,36,15,26,17,29,30,25,42,8,28]),([w3,w1,w23,w29,w0,w2],[4,9,6,5,7,36,15,26,17,29,30,25,42,8,28]),([w168,w3,w5,w1,w0,w2],[4,10,22,5,17,9,15,30,24,28,13,7,20,2,49,0]),([w233,w3,w5,w1,w0,w2],[89,38,7,30,5,53,28,4,10,23,20,2]),([w5,w22,w1,w4,w41,w2],[22,3,24,44,65,16,14,25,12,18,5,28,50,66,41,4,60,7,46,17,0])]
noncomputable def stop_G5x33:=[([w1,w66,w8,w0,w2,w7],[15,26,18,4,12,2,9,8,63,5,20,25,1,7,0]),([w3,w1,w6,w8,w2,w126],[4,6,13,3,47,36,12,5,0,29,17,15,8,7])]
noncomputable def stop_G5x34:=[([w9,w1,w23,w4,w0,w7],[18,3,6,2,40,1,48,9,16,78,34,13,64,25,0]),([w9,w1,w117,w4,w0,w7],[86,6,20,2,3,42,25,1,18,9,14,16,0]),([w21,w6,w4,w0,w41,w2],[86,14,6,18,25,1,20,2,3,12,8,17]),([w1,w6,w56,w8,w2],[85,7,17,13,16,9,0,5,18,6,15]),([w3,w1,w263,w29,w0,w2],[4,9,63,5,12,7,36,15,26,37,29,30,8])]
noncomputable def stop_G5x35:=[([w13,w6,w4,w2,w7,w19],[1,6,9,18,51,3,13,27,190,0,21,77,8,71,17]),([w27,w1,w6,w40,w0,w7],[85,13,1,11,5,18,81,25,14,0]),([w5,w33,w20,w1,w2,w7],[3,15,5,1,10,9,4,24,2,0,20,28,21,14,7]),([w5,w50,w22,w1,w2,w7],[3,15,5,10,1,24,4,0,8,65,63,12,28,14,7]),([w31,w5,w1,w26,w0,w7],[26,34,4,2,3,24,28,5,18,87,1,13,7,38,19,17,0]),([w14,w3,w6,w8,w2],[156,36,15,6,3,1,7,11,4,5,0,2])]
noncomputable def stop_G5x36:=[([w14,w10,w6,w4,w0,w7],[6,1,48,20,11,34,86,25,18,14,23,0]),([w43,w1,w6,w8,w2,w7],[12,4,2,13,6,5,8,0,16,25,21,18,9,3,7]),([w9,w43,w1,w6,w4,w7],[6,20,2,1,18,12,13,25,8,86,16,21,0]),([w1,w23,w8,w0,w2,w7],[15,26,18,4,42,2,9,8,6,5,20,25,1,7,0]),([w3,w20,w6,w4,w2,w15],[88,14,20,2,6,12,37,45,0,17,21,1,62]),([w3,w1,w23,w8,w57,w2],[4,9,7,36,15,2,26,17,42,8,5,28]),([w3,w5,w191,w1,w0,w2],[4,9,10,15,44,5,24,7,30,20,59,22,0])]
noncomputable def stop_G5x37:=[([w3,w10,w6,w84,w0,w2],[4,6,5,1,37,3,15,29,18,7,14,17,0]),([w10,w6,w56,w4,w0,w2],[20,1,13,25,6,16,21,0,14,18,17,41]),([w3,w10,w6,w61,w0,w2],[4,6,5,1,3,15,7,36,0,18,51,14,17,28,66]),([w3,w10,w6,w29,w0,w2],[4,6,5,1,37,3,15,29,18,7,14,17,0]),([w3,w111,w6,w8,w0,w2],[4,7,2,11,36,3,16,6,22,1,5,8,17,37,0]),([w3,w34,w6,w8,w0,w2],[4,7,2,11,36,3,16,0,6,22,1,5,17,37]),([w3,w5,w1,w113,w8,w2],[4,9,15,24,7,2,21,3,19,63,5,28,0]),([w78,w3,w5,w1,w8,w2],[89,132,26,22,15,5,9,2,4,3,36,49])]
noncomputable def stop_G5x38:=[([w21,w6,w8,w0,w2,w7],[15,3,4,2,12,18,1,6,0,5,25,8,7]),([w10,w6,w8,w0,w2,w7],[1,6,5,15,85,3,0,31,14,18,2,4]),([w31,w6,w8,w0,w2,w7],[15,3,4,2,12,88,0,18,38,5,7]),([w32,w5,w1,w4,w2,w19],[10,3,14,19,17,51,50,27,1,0,65,6,24,48,28,32]),([w5,w1,w67,w8,w0,w7],[34,3,4,11,18,26,88,8,5,7]),([w9,w5,w1,w26,w8,w7],[3,21,2,18,7,9,1,5,24,28,26,15,4,19,154]),([w9,w5,w1,w53,w8,w7],[3,19,7,1,4,9,24,21,88,0,78,50,18]),([w132,w49,w6,w4,w0,w2],[20,6,27,17,2,41,13,21,29,3,53,11,0]),([w58,w3,w10,w8,w0,w2],[4,3,15,14,7,2,11,52,36,6,1,74,28,0]),([w9,w71,w3,w1,w6,w8],[4,5,3,12,7,49,1,9,32,0,26,6,29,18,22])]
noncomputable def stop_G5x39:=[([w9,w13,w6,w4,w7],[88,12,20,35,13,6,1,3,2,18,287,0,32]),([w38,w1,w6,w8,w2,w7],[1,6,3,35,18,91,5,8,15,12,65,4,0]),([w149,w5,w1,w4,w7],[292,18,31,19,10,1,32,3,35,51,13,8,0]),([w3,w13,w6,w40,w0,w2],[4,6,7,1,5,3,15,36,0,18,51,56,28,13,66]),([w3,w188,w6,w40,w0,w2],[85,37,5,4,3,15,29,2,22,0]),([w236,w3,w17,w8,w0,w2],[295,12,7,85,4,15,3,2,21]),([w101,w3,w6,w8,w0,w2],[4,15,3,36,85,12,2,7,17,28,1,75,5,0]),([w164,w3,w6,w29,w0,w2],[4,15,3,5,7,11,88,36,6,29,38,25,12]),([w5,w193,w1,w0,w41,w2],[22,3,24,53,13,23,16,4,60,44,63,6,12,5,28,0])]
noncomputable def stop_G5x40:=[([w17,w6,w8,w0,w2,w7],[12,4,15,3,2,85,0,18,21,1,5]),([w9,w1,w6,w8,w7],[5,6,1,7,12,3,35,0,18,2,184,4]),([w3,w39,w6,w8,w0,w2],[4,3,15,6,1,7,2,11,0,29,18,52,17,28]),([w10,w35,w6,w8,w0,w2],[1,6,5,130,15,3,4,14,29,12,2,25,11,7,0]),([w63,w3,w6,w4,w0,w2],[20,36,3,45,1,37,6,23,0,29,13,41,19,32]),([w3,w33,w6,w8,w0,w2],[4,3,12,2,7,15,88,21]),([w3,w17,w6,w61,w0,w2],[85,12,7,4,3,15,2,29,21]),([w17,w82,w6,w8,w0,w2],[7,85,17,22,3,4,2,21,15]),([w3,w186,w6,w8,w0,w2],[4,12,2,7,22,9,36,15,1,38,5,8,28]),([w3,w190,w6,w29,w0,w2],[4,12,5,7,3,15,37,2,29,18,22,38])]
noncomputable def stop_G5x41:=[([w1,w6,w40,w0,w2,w7],[85,13,1,2,25,15,5,18,81,3,0]),([w5,w109,w1,w8,w0,w7],[3,34,4,11,26,8,5,0,42,12,7,18,10,17,53,56,28]),([w5,w20,w1,w8,w2,w7],[87,1,5,9,15,4,3,6,20,21,28,59,7,0]),([w5,w22,w1,w8,w2,w7],[87,1,5,15,3,4,65,8,6,24,12,10,28,7,0]),([w3,w10,w6,w8,w57,w2],[4,3,15,6,1,7,2,11,0,29,18,52,17,28]),([w3,w1,w6,w67,w0,w2],[4,7,2,11,3,16,6,1,5,28,15,41,79,37,0]),([w3,w1,w6,w213,w0,w2],[20,6,23,13,1,37,3,47,36,29,56,28,41,0]),([w3,w1,w6,w208,w0,w2],[4,7,2,11,3,47,6,1,5,28,23,22,37,0]),([w3,w1,w6,w210,w0,w2],[4,7,2,1,5,6,13,11,28,23,15,0]),([w3,w5,w20,w1,w29,w2],[4,9,44,5,22,15,10,24,7,30,20,0])]
noncomputable def stop_G5x42:=[([w10,w6,w4,w0,w57,w7],[88,48,20,11,1,34,0,6,52,25,17]),([w9,w5,w13,w1,w8,w7],[87,1,3,5,24,10,4,7,0,96,15,6,32]),([w9,w5,w20,w1,w4,w7],[3,14,10,2,62,21,24,19,0,12,13,1,37,6,64]),([w9,w5,w13,w53,w4,w7],[3,10,2,62,19,9,21,24,13,73,6,18,53,32,14,15]),([w5,w1,w54,w8,w0,w7],[34,3,42,4,11,8,1,5,10,0,12,6,20,18,7,28]),([w9,w5,w22,w1,w4,w7],[3,24,19,14,10,23,31,1,0,12,13,65,37,6,20,32]),([w86,w5,w22,w1,w4,w7],[3,14,10,23,31,1,19,24,0,12,13,85,37,6,20,32]),([w5,w1,w76,w8,w0,w7],[15,3,42,4,11,8,1,5,10,0,12,6,20,18,7,28]),([w14,w3,w5,w1,w8,w2],[5,2,1,7,9,22,4,8,32,0,28,17,20,6,53,55]),([w95,w3,w5,w1,w8,w2],[5,2,26,22,1,7,9,4,19,0,39,17,15])]
noncomputable def stop_G5x43:=[([w38,w13,w6,w4,w2,w7],[6,1,18,9,35,91,3,85,13,21,77,20,50,0]),([w14,w5,w1,w4,w69,w7],[42,3,34,1,13,10,19,23,6,25,20,14,41,32,0]),([w25,w5,w1,w8,w2,w19],[87,35,1,2,71,3,4,5,0,19,65,28,32])]
noncomputable def stop_G5x44:=[([w14,w6,w4,w0,w7],[288,14,20,11,31,0,6,18,1,25,86,85]),([w52,w6,w0,w2,w7],[85,88,3,8,25,1,38,2,14,20,0,12,31]),([w44,w6,w0,w2,w7],[85,13,1,25,3,38,0,31,12,20,5,14]),([w38,w5,w39,w1,w4,w7],[3,1,10,31,34,27,13,85,51,25,12,6,50,20,18,32,0]),([w5,w44,w1,w0,w2,w19],[3,53,10,24,19,33,0,14,63,25,17,20,38,55,60,59,50,46]),([w3,w135,w6,w0,w2],[200,86,6,14,21,13,12,8,20,2,46,1,85,0]),([w3,w33,w6,w0,w2],[85,12,3,7,4,2,15,1,0,38,5,21]),([w9,w3,w17,w6,w8,w2],[2,5,7,4,85,22,9,0,36,17,18,21,38,1])]
noncomputable def stop_G5x45:=[([w10,w28,w6,w4,w0,w7],[1,6,13,20,0,18,11,86,14,17,34,25,73,48]),([w1,w6,w4,w122,w0,w7],[1,11,20,86,12,8,6,16,3,14,28,0]),([w1,w6,w4,w218,w0,w7],[1,20,11,18,16,3,12,27,14,6,86,8,28,25,0]),([w1,w6,w8,w18,w0,w7],[1,6,18,9,5,7,12,2,15,8,4,3,16,28,107,17,0]),([w9,w5,w48,w1,w8,w7],[3,5,24,1,19,31,2,0,96,7,18,4,41]),([w14,w3,w10,w6,w8,w2],[2,1,6,5,15,3,11,0,4,36,7,156,14,32]),([w43,w14,w3,w6,w4,w2],[20,6,41,1,36,13,19,3,21,0,8,25,14,32]),([w3,w10,w28,w6,w8,w2],[4,6,13,5,7,0,16,36,15,18,14,17,3]),([w78,w3,w5,w1,w26,w8],[89,132,22,26,39,3,5,2,4,49]),([w9,w78,w3,w5,w1,w8],[4,3,2,22,49,9,1,21,15,5,36,26])]
noncomputable def stop_G5x46:=[([w10,w6,w4,w69,w0,w7],[1,6,13,48,18,34,31,14,86,85,23,5,25,11,51,20,0]),([w25,w6,w4,w18,w0,w7],[3,6,86,18,13,31,0,20,69,5,60,25,17]),([w3,w17,w28,w6,w8,w2],[85,12,7,4,54,15,29,51,13,294,3,0])]
noncomputable def stop_G5x47:=[([w54,w6,w4,w0,w7],[85,86,14,25,6,13,31,1,20,11,0,18,5]),([w20,w6,w4,w2,w7],[85,88,13,18,6,3,1,2,20,31,0,8,12]),([w22,w6,w4,w2,w7],[85,13,18,6,3,31,0,1,12,20,8]),([w9,w21,w3,w6,w8,w2],[36,4,15,6,1,2,9,7,0,5,17,62,3]),([w9,w3,w10,w6,w8,w2],[2,1,6,15,4,21,7,0,11,29,18,14,32,3]),([w3,w20,w6,w8,w2],[85,12,3,7,4,2,15,5,36,30,21,1,0]),([w71,w31,w3,w6,w0,w2],[15,4,3,5,17,38,2,11,6,22,85,7,13,12,49,0]),([w9,w31,w3,w6,w8,w2],[2,22,9,4,7,5,0,36,85,17,1,38,49]),([w9,w3,w34,w6,w8,w2],[2,1,6,4,7,3,21,32,8,11,22,0])]
noncomputable def stop_G5x48:=[([w10,w1,w6,w8,w0,w7],[1,6,5,7,11,118,8,4,12,17,34,16,3,25,0]),([w38,w5,w10,w1,w8,w7],[3,1,19,34,5,8,4,7,0,11,42,12,18,32]),([w3,w114,w6,w4,w0,w2],[20,6,19,41,1,13,11,0,29,18,3,21,25,14]),([w3,w33,w20,w6,w2],[85,12,15,7,4,2,21,0,30,5,1,3]),([w24,w3,w6,w8,w2,w15],[4,15,3,6,2,12,0,18,29,38,11,17,1,28,32]),([w3,w1,w6,w26,w8,w15],[4,2,3,36,47,12,11,0,22,55,5,32,6,28]),([w9,w3,w5,w1,w76,w8],[2,3,21,22,5,7,4,11,90,9,17,32,63,6,0])]
noncomputable def stop_G5x49:=[([w5,w39,w1,w4,w7,w19],[3,1,34,10,35,13,27,0,25,12,51,18,17,71,69,50]),([w9,w24,w5,w1,w8,w7],[3,19,1,5,24,15,0,9,4,18,89,7,20,59]),([w102,w5,w1,w8,w0,w2],[4,3,15,24,2,1,8,5,0,20,154,26,17,53,14,28,75]),([w144,w1,w6,w4,w0,w2],[1,13,18,9,20,2,25,6,23,17,14,41,3,0]),([w3,w1,w116,w6,w8,w2],[4,7,2,13,6,11,36,5,8,21,32,3,0]),([w9,w3,w5,w33,w1,w2],[2,3,1,21,9,22,19,4,0,17,7]),([w14,w5,w1,w35,w8,w2],[8,2,1,7,15,3,4,5,9,0,28,24,6,53,41,55]),([w1,w82,w66,w8,w0,w2],[22,4,7,29,17,9,2,26,8,5,25])]
noncomputable def stop_G5x50:=[([w199,w6,w4,w0,w2,w7],[85,13,1,25,6,3,31,14,5]),([w58,w10,w6,w4,w0,w7],[85,8,25,6,1,11,13,0]),([w14,w5,w1,w4,w0,w7],[3,34,10,11,23,14,1,19,0,12,42,13,6,25,20]),([w14,w5,w1,w8,w2,w7],[87,1,8,9,15,4,5,28,6,20,53,59,7,0]),([w14,w5,w1,w8,w0,w7],[3,34,7,11,16,15,10,1,5,4,19,0]),([w94,w5,w1,w8,w0,w7],[3,21,7,11,34,88,8,5,12,42,63,6,4,0]),([w9,w25,w5,w1,w8,w7],[87,35,89,31,5,1,0,3,7]),([w1,w35,w23,w8,w0,w2],[15,4,29,9,42,2,7,3,6,1,8,5,25]),([w14,w3,w1,w23,w8,w2],[5,2,131,1,6,7,4,15,9,36,17,20,41,0]),([w9,w3,w1,w66,w8,w2],[2,22,3,1,63,9,4,7,5,73,17,36,15,0])]
noncomputable def stop_G5x51:=[([w10,w137,w6,w4,w0,w7],[85,13,1,25,6,289,34,11,5]),([w21,w5,w34,w4,w0,w7],[3,23,16,42,14,34,69,19,18,56,53,13,68,20,41,7,46]),([w5,w10,w1,w8,w7,w15],[3,34,4,1,19,8,5,11,0,42,12,20,18,17,28]),([w5,w22,w1,w4,w2,w19],[3,14,10,24,19,33,51,65,1,0,6,17,50,48,60,62]),([w9,w3,w1,w23,w8,w2],[2,21,3,1,6,9,36,4,17,7,0]),([w9,w3,w1,w117,w8,w2],[2,21,3,1,6,36,9,4,17,7,0])]
noncomputable def stop_G5x52:=[([w97,w6,w4,w0,w2,w7],[14,1,86,6,25,18,20,2,3,41,0]),([w46,w25,w6,w4,w0,w2],[18,3,6,17,20,50,85,13,1,86,64,25,14,65,11,9,32,0]),([w157,w1,w6,w4,w0,w2],[20,1,65,17,2,6,13,18,85,14,50,47,16,32,0]),([w1,w77,w6,w8,w0,w7],[18,1,5,6,4,11,117,8,3,12,7,47,9,25,0]),([w1,w116,w6,w4,w0,w7],[1,13,25,6,20,11,187,18,3,0]),([w9,w32,w5,w1,w4,w7],[24,3,14,10,35,31,1,0,19,17,50,62]),([w9,w25,w5,w13,w4,w7],[24,3,10,27,35,19,31,14,18,15,62,4,60,0]),([w46,w14,w5,w1,w4,w7],[3,34,10,42,32,14,11,0,19,35,25,23,12,28,15]),([w5,w10,w1,w8,w7,w19],[3,34,1,19,11,8,5,0,42,12,35,18,17,71,28,7])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BN (BL stop_G5x6) (BL stop_G5x7)))) (BN (BN (BN (BL stop_G5x8) (BL stop_G5x9)) (BL stop_G5x10)) (BN (BL stop_G5x11) (BN (BL stop_G5x12) (BL stop_G5x13))))) (BN (BN (BN (BN (BL stop_G5x14) (BL stop_G5x15)) (BN (BL stop_G5x16) (BL stop_G5x17))) (BN (BN (BL stop_G5x18) (BL stop_G5x19)) (BN (BL stop_G5x20) (BL stop_G5x21)))) (BN (BN (BN (BL stop_G5x22) (BL stop_G5x23)) (BN (BL stop_G5x24) (BL stop_G5x25))) (BN (BN (BL stop_G5x26) (BL stop_G5x27)) (BN (BL stop_G5x28) (BL stop_G5x29)))))) (BN (BN (BN (BN (BN (BL stop_G5x30) (BL stop_G5x31)) (BN (BL stop_G5x32) (BL stop_G5x33))) (BN (BN (BL stop_G5x34) (BL stop_G5x35)) (BL stop_G5x36))) (BN (BN (BN (BL stop_G5x37) (BL stop_G5x38)) (BL stop_G5x39)) (BN (BN (BL stop_G5x40) (BL stop_G5x41)) (BN (BL stop_G5x42) (BL stop_G5x43))))) (BN (BN (BN (BL stop_G5x44) (BL stop_G5x45)) (BN (BN (BL stop_G5x46) (BL stop_G5x47)) (BL stop_G5x48))) (BN (BN (BL stop_G5x49) (BL stop_G5x50)) (BN (BL stop_G5x51) (BL stop_G5x52))))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x23 : K true stop_T stop_t 4 stop_D4 stop_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x24 : K true stop_T stop_t 4 stop_D4 stop_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x25 : K true stop_T stop_t 4 stop_D4 stop_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x26 : K true stop_T stop_t 4 stop_D4 stop_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x27 : K true stop_T stop_t 4 stop_D4 stop_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x28 : K true stop_T stop_t 4 stop_D4 stop_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x29 : K true stop_T stop_t 4 stop_D4 stop_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x30 : K true stop_T stop_t 4 stop_D4 stop_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x31 : K true stop_T stop_t 4 stop_D4 stop_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x32 : K true stop_T stop_t 4 stop_D4 stop_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x33 : K true stop_T stop_t 4 stop_D4 stop_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x34 : K true stop_T stop_t 4 stop_D4 stop_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x35 : K true stop_T stop_t 4 stop_D4 stop_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x36 : K true stop_T stop_t 4 stop_D4 stop_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x37 : K true stop_T stop_t 4 stop_D4 stop_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x38 : K true stop_T stop_t 4 stop_D4 stop_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x39 : K true stop_T stop_t 4 stop_D4 stop_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x40 : K true stop_T stop_t 4 stop_D4 stop_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x41 : K true stop_T stop_t 4 stop_D4 stop_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x42 : K true stop_T stop_t 4 stop_D4 stop_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x43 : K true stop_T stop_t 4 stop_D4 stop_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x44 : K true stop_T stop_t 4 stop_D4 stop_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x45 : K true stop_T stop_t 4 stop_D4 stop_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x46 : K true stop_T stop_t 4 stop_D4 stop_G5x46 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x47 : K true stop_T stop_t 4 stop_D4 stop_G5x47 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x48 : K true stop_T stop_t 4 stop_D4 stop_G5x48 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x49 : K true stop_T stop_t 4 stop_D4 stop_G5x49 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x50 : K true stop_T stop_t 4 stop_D4 stop_G5x50 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x51 : K true stop_T stop_t 4 stop_D4 stop_G5x51 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x52 : K true stop_T stop_t 4 stop_D4 stop_G5x52 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)) (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LL stop_B stop_W stop_I4 stop_C5x7)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LL stop_B stop_W stop_I4 stop_C5x9)) (LL stop_B stop_W stop_I4 stop_C5x10)) (LN (LL stop_B stop_W stop_I4 stop_C5x11) (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LL stop_B stop_W stop_I4 stop_C5x13))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LL stop_B stop_W stop_I4 stop_C5x15)) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)) (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x22) (LL stop_B stop_W stop_I4 stop_C5x23)) (LN (LL stop_B stop_W stop_I4 stop_C5x24) (LL stop_B stop_W stop_I4 stop_C5x25))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x26) (LL stop_B stop_W stop_I4 stop_C5x27)) (LN (LL stop_B stop_W stop_I4 stop_C5x28) (LL stop_B stop_W stop_I4 stop_C5x29)))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x30) (LL stop_B stop_W stop_I4 stop_C5x31)) (LN (LL stop_B stop_W stop_I4 stop_C5x32) (LL stop_B stop_W stop_I4 stop_C5x33))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x34) (LL stop_B stop_W stop_I4 stop_C5x35)) (LL stop_B stop_W stop_I4 stop_C5x36))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x37) (LL stop_B stop_W stop_I4 stop_C5x38)) (LL stop_B stop_W stop_I4 stop_C5x39)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x40) (LL stop_B stop_W stop_I4 stop_C5x41)) (LN (LL stop_B stop_W stop_I4 stop_C5x42) (LL stop_B stop_W stop_I4 stop_C5x43))))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x44) (LL stop_B stop_W stop_I4 stop_C5x45)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x46) (LL stop_B stop_W stop_I4 stop_C5x47)) (LL stop_B stop_W stop_I4 stop_C5x48))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x49) (LL stop_B stop_W stop_I4 stop_C5x50)) (LN (LL stop_B stop_W stop_I4 stop_C5x51) (LL stop_B stop_W stop_I4 stop_C5x52))))))
noncomputable def stop_G6x0:=[([w25,w6,w4,w0,w2,w7],[85,31,8,3,37,0,10,29,86,1,16,12,33,116]),([w1,w6,w4,w0,w2,w7,w15],[86,10,33,16,37,85,2,0,29,3,14,12,47,57,107]),([w1,w36,w4,w0,w2,w7],[93,86,10,33,3,19,27,16,14,2,0,29,48,12,35,1]),([w38,w5,w10,w1,w4,w0,w7],[3,10,21,1,19,35,31,0,42,13,11,12,70,14,23,48,40,50]),([w59,w1,w4,w0,w2,w7],[87,86,44,10,33,2,30,8,14,29,3,26,12,40,0]),([w3,w1,w28,w6,w4,w2,w15],[91,12,10,1,66,20,13,37,47,36,51,14,85,8,23,0]),([w175,w1,w6,w4,w0,w2],[88,91,10,37,12,1,20,11,2,13,97,8]),([w3,w5,w10,w1,w8,w2,w15],[90,1,4,9,15,19,0,87,2,11,149,8,27,17,28,7]),([w31,w3,w5,w1,w8,w2,w15],[4,26,2,17,9,15,11,88,8,5,19,0,39,24,38,7]),([w9,w71,w3,w5,w1,w8],[89,198,5,61,39,49,1,7,0,24,26,21,32,4,2,9,19])]
noncomputable def stop_G6x1:=[([w13,w6,w4,w0,w2,w7],[88,14,10,85,0,35,1,13,2,29,12,59,162,27]),([w10,w6,w4,w0,w7],[116,0,8,85,48,37,31,1,10,11,110,86,13,12,41]),([w24,w6,w4,w0,w2,w7],[85,86,3,8,37,10,0,29,125,45,59,2,31,1,12]),([w1,w6,w4,w0,w2,w7,w19],[1,29,16,0,10,37,35,85,12,2,166,14,86,51,13,57]),([w132,w3,w13,w6,w4,w0,w2],[85,88,20,41,12,2,10,13,1,0,27,11]),([w3,w5,w1,w113,w4,w0,w2],[88,33,24,3,21,10,2,9,45,0,17,30,70,37,74,23,7,62]),([w3,w5,w1,w67,w8,w0,w2],[4,9,7,15,39,11,2,26,88,8,5,0]),([w24,w3,w5,w1,w29,w0,w2],[90,95,15,9,5,4,30,0,3,44,24,23,10,7]),([w3,w5,w197,w1,w8,w0,w2],[90,93,1,15,4,9,8,87,24,7,10,2,195,6,5,19,0]),([w232,w3,w5,w1,w4,w2],[86,19,10,33,3,39,2,9,32,14,8,30,66,44,1,43,49,26,62])]
noncomputable def stop_G6x2:=[([w1,w6,w8,w0,w2,w7],[0,85,1,29,26,2,27,10,12,33,9,133,16,35,8]),([w1,w118,w4,w0,w2,w7],[93,86,10,8,37,3,35,43,31,29,2,0,16,1,12]),([w3,w10,w6,w4,w0,w57,w2],[88,20,3,1,45,37,10,0,2,41,29,80,52,12,11]),([w3,w1,w28,w6,w8,w2],[85,2,12,23,0,39,4,13,128,16,8,91,47,10,41]),([w3,w5,w1,w54,w8,w0,w2],[90,16,1,4,15,9,8,10,0,87,11,2,7,28,62]),([w9,w3,w5,w1,w8,w140,w2],[89,26,5,7,2,39,61,21,9,53,19,15,1]),([w3,w5,w1,w76,w8,w0,w2],[85,4,5,9,90,1,10,26,0,15,2,11])]
noncomputable def stop_G6x3:=[([w14,w3,w5,w1,w4,w0,w2],[33,16,14,10,23,9,2,21,11,0,1,13,19]),([w64,w3,w5,w1,w8,w0,w2],[90,1,4,9,15,85,8,87,24,30,3,95,46,2,17,27,28,32,0]),([w14,w3,w5,w1,w8,w0,w2],[4,16,15,7,9,2,21,11,10,1,0,8,41,19]),([w94,w3,w5,w1,w8,w0,w2],[4,26,15,7,2,11,21,9,88,0,8,27,41]),([w3,w5,w17,w1,w8,w2,w15],[89,26,4,17,2,15,11,0,188,149,8,5,19,55,13,7])]
noncomputable def stop_G6x4:=[([w9,w16,w5,w1,w4,w7],[87,88,23,21,27,24,19,10,44,29,30,62,8,86,14,0]),([w9,w5,w48,w1,w4,w0,w7],[86,10,24,19,3,40,2,0,31,12,1,129,30,70,14,23,41]),([w58,w3,w10,w6,w4,w0,w2],[85,88,37,10,20,2,8,1,0,13,11]),([w3,w5,w109,w1,w8,w0,w2],[4,9,15,7,2,11,26,0,93,8,27,90,131,39,10,17,53,56,41,28]),([w3,w5,w20,w1,w8,w0,w2],[85,7,4,24,9,2,15,16,21,0])]
noncomputable def stop_G6x5:=[([w5,w1,w4,w122,w0,w7],[87,262,263,23,14,86,11,16,8,0,29,35,10,24]),([w24,w5,w1,w8,w0,w2,w7],[9,10,8,15,1,3,0,2,89,113,27,61,24,14,30,78,64,28,23]),([w5,w1,w8,w18,w0,w7],[87,266,89,15,40,16,1,27,4,0,29,10,24,8,28,99,57,2]),([w64,w3,w6,w4,w0,w2],[88,189,14,10,36,12,0,3,20,2,8,85,13,1,41,32]),([w14,w3,w6,w4,w0,w2],[276,191,14,41,86,11,3,0,20,10,2,39,19,1]),([w1,w6,w56,w4,w0,w2],[85,1,23,12,29,16,9,0,10,127,20,13,37,59,41]),([w3,w1,w262,w6,w8,w0,w2],[85,4,46,12,2,36,115,26,47,27,3,1,0]),([w3,w1,w23,w4,w0,w57,w2],[88,33,26,17,36,45,2,16,40,10,0,9,42])]
noncomputable def stop_G6x6:=[([w25,w5,w1,w8,w0,w2,w7],[89,35,87,8,31,0,1,3,27,24,105,2,28,50,23]),([w3,w5,w1,w215,w0,w2],[87,86,44,10,9,56,33,16,28,39,30,2,43,23,19,0]),([w3,w5,w1,w214,w0,w2],[85,87,15,9,44,28,4,39,2,26,37,0]),([w3,w5,w1,w67,w0,w2],[87,282,15,61,7,39,88,30,2,11,0,3,4,5,26,28,23]),([w3,w5,w1,w211,w0,w2],[87,86,15,10,28,9,16,4,39,30,2,40,13,43,27,66,0])]
noncomputable def stop_G6x7:=[([w25,w5,w13,w4,w0,w2,w7],[93,87,31,35,13,1,14,3,15,24,48,59,27,71,64,0]),([w14,w5,w1,w4,w0,w2,w7],[87,86,19,10,33,16,3,21,1,2,0,43,23]),([w5,w48,w1,w8,w0,w2,w7],[87,1,8,31,30,0,3,24,27,2,61,113,118,12,33,28]),([w5,w1,w4,w278,w2,w7],[85,87,35,8,1,19,21,30,29,14,51]),([w9,w3,w1,w77,w6,w4,w0],[86,10,20,37,2,85,23,1,11,0,36,12,41,21,3,47,9]),([w3,w5,w1,w217,w0,w2],[85,89,3,39,15,10,5,9,1,4,30,2,32,0]),([w31,w3,w5,w1,w26,w0,w2],[4,26,7,15,2,10,9,28,0,87,1,30,5,53,13,38,41,19,17])]
noncomputable def stop_G6x8:=[([w21,w5,w1,w4,w18,w0,w7],[87,86,16,23,10,2,3,14,1,40,8,28,19,57,0]),([w30,w5,w1,w51,w0,w7],[87,86,186,28,33,93,19,29,3,26,14,15,40,0]),([w9,w25,w5,w1,w4,w0,w7],[87,1,35,95,0,31,24,19,23,3,13,85,40,70,32]),([w38,w5,w1,w8,w2,w7],[87,268,89,31,35,1,92,0,8,27,19,29,24,65,4]),([w24,w3,w6,w4,w0,w2,w15],[88,3,10,45,20,0,2,36,12,29,37,11,79,1,23])]
noncomputable def stop_G6x9:=[([w32,w5,w1,w4,w0,w2,w7],[88,35,31,27,3,14,10,1,0,85,19,13,24,50,57]),([w10,w1,w23,w4,w0,w7],[93,86,10,108,8,37,1,40,11,0,29,42,26,16]),([w5,w1,w4,w220,w2,w7],[87,86,44,31,35,47,29,2,43,10,30,8,19,66]),([w9,w24,w5,w1,w4,w0,w7],[87,1,9,23,2,0,21,19,3,30,13,95,40,70,43,45]),([w1,w35,w6,w4,w0,w2],[85,86,94,10,26,2,20,16,12,40,14,3,8,0]),([w24,w3,w6,w8,w0,w2],[85,4,15,3,12,23,0,39,2,112,1,10,8,36]),([w1,w6,w119,w4,w0,w2],[85,86,10,13,37,11,35,47,20,2,0,14,1,8]),([w27,w3,w1,w6,w4,w18,w0],[20,10,2,36,8,66,11,1,85,23,41,9,46,12,14,37,0]),([w1,w6,w4,w0,w41,w2],[88,37,20,16,12,1,13,10,3,2,0,29,23,278,41,8]),([w3,w5,w33,w20,w1,w0,w2],[4,9,24,7,2,15,16,21,88,0])]
noncomputable def stop_G6x10:=[([w27,w1,w6,w4,w0,w7],[85,13,10,0,11,1,8,29,37,86,12,16,33,116,14,3]),([w5,w13,w1,w8,w0,w2,w7],[87,1,16,15,2,0,30,24,61,140,12,8,64,13,27,23]),([w30,w5,w10,w4,w0,w7],[87,86,93,8,10,31,35,14,3,44,30,11,40,21,29,16,0]),([w5,w20,w1,w4,w0,w2,w7],[87,88,1,16,2,43,21,0,9,14,24,64,23]),([w5,w22,w1,w4,w0,w2,w7],[87,85,35,89,0,31,86,1,16,33,14,65]),([w9,w5,w1,w8,w7],[96,87,27,24,1,4,2,89,0,35,31,19,9,29]),([w9,w43,w3,w1,w6,w4,w2],[20,10,1,36,23,13,19,85,86,3,9,0,8,51,12,37,16,29,21,41]),([w3,w5,w1,w26,w8,w15],[89,195,132,15,39,17,5,0,26,4,2,11,87,3,55,32,28]),([w9,w3,w5,w1,w8,w70],[89,87,196,5,7,15,26,4,2,24,0,19,39,32,49]),([w42,w3,w5,w1,w8,w15],[87,89,286,17,5,15,4,2,3,11,0,55,148,39,6,75,32,49]),([w165,w5,w1,w4,w0,w41,w2],[88,87,16,44,10,24,0,3,54,13,56,41,5,4,7,17])]
noncomputable def stop_G6x11:=[([w30,w1,w6,w4,w0,w7],[85,86,8,10,26,40,11,0,108,16,1,37,12,14,35]),([w9,w1,w6,w4,w0,w7],[107,23,2,0,16,29,35,86,10,12,37,1,184,85])]
noncomputable def stop_G6x12:=[([w32,w5,w1,w4,w0,w2],[88,260,43,31,24,50,0,16,14,10,35,2,171,1,32]),([w9,w5,w13,w1,w4,w0,w7],[87,88,1,23,30,24,0,2,14,16,12,124,40,19]),([w5,w10,w1,w8,w0,w7],[117,27,87,40,85,0,1,16,10,15,11,42,31,3,21,35]),([w5,w34,w1,w4,w0,w7],[88,187,19,23,10,1,26,27,0,42,35,34,11,16,14,85,31]),([w9,w3,w1,w23,w4,w0,w2],[33,36,3,10,1,2,21,9,37,40,0,13,17,45,16,62]),([w5,w1,w26,w8,w138,w0,w2],[89,15,26,7,4,2,18,153,3,8,5,9,87]),([w9,w3,w1,w117,w4,w0,w2],[86,6,20,3,2,36,21,37,1,9,0,17,23,16])]
noncomputable def stop_G6x13:=[([w142,w1,w6,w4,w0,w2,w7],[85,13,10,1,37,29,8,2,0,86,35,14,9,3]),([w38,w1,w6,w4,w0,w2,w7],[10,1,29,3,35,37,0,91,12,33,85,86,13,14,59,16,65]),([w3,w1,w77,w6,w8,w0,w2],[85,4,1,2,27,11,0,10,114,36,3,91,47,9]),([w3,w1,w116,w6,w4,w0,w2],[20,23,2,11,1,13,37,10,183,0,36,3]),([w229,w5,w1,w4,w0,w2],[87,86,44,21,9,16,2,43,10,27,29,30,14,24]),([w21,w3,w5,w34,w4,w0,w2],[3,11,2,19,93,14,31,16,21,69,9,39,13,68,4,60,44,7,46,0]),([w14,w5,w1,w35,w4,w0,w2],[16,14,33,10,40,9,21,2,11,0,1,13,19]),([w9,w3,w5,w52,w1,w0,w2],[33,3,10,14,21,2,9,1,19,0,46,13,17,70,32]),([w42,w3,w5,w17,w1,w0,w2],[4,3,7,15,2,10,9,8,0,85,1,30,5,13,17,39,19,75,41]),([w9,w3,w5,w110,w1,w0,w2],[61,3,10,14,21,2,9,1,19,0,7,5,17,64,70,32])]
noncomputable def stop_G6x14:=[([w5,w39,w1,w4,w0,w7],[88,259,10,8,1,0,26,23,11,16,35,21,42,29,19,57,14,31]),([w5,w1,w4,w0,w224,w7],[87,86,44,31,35,3,29,2,40,10,30,19,8,23]),([w5,w1,w26,w8,w0,w2,w7],[87,15,89,26,4,2,29,3,8,9,95,27,20,182,23,0]),([w9,w5,w1,w4,w18,w7],[87,86,1,21,23,9,30,13,27,29,26,40,2,14,24,32]),([w9,w5,w1,w53,w4,w0,w7],[95,10,9,23,2,19,0,21,86,1,3,40,30,70]),([w3,w1,w6,w4,w0,w2,w126],[20,37,1,10,13,36,3,47,0,12,85,29,57,14,86,23]),([w3,w1,w6,w8,w0,w2,w70],[4,2,36,3,47,12,27,165,0,10,11,15,8,85,55,1,46]),([w14,w3,w1,w23,w4,w0,w2],[33,45,16,10,40,9,2,21,11,0,1,13,41,37]),([w239,w3,w5,w4,w0,w2],[87,86,19,16,33,9,14,2,39,8,10,41,30,17,43,48])]
noncomputable def stop_G6x15:=[([w5,w1,w8,w2,w7,w19],[87,267,89,35,1,15,27,0,2,8,147,29,19,24,71,28,57]),([w14,w3,w10,w6,w4,w0,w2],[86,10,191,37,45,3,0,1,20,2,36,41,11,14,23]),([w3,w10,w28,w6,w4,w0,w2],[85,20,1,10,0,36,13,86,16,41,64,51,14,3,48,66]),([w3,w182,w1,w8,w0,w2],[93,89,16,7,39,6,9,21,5,1,2,4,0]),([w9,w3,w5,w1,w26,w8,w2],[90,9,21,2,1,39,3,89,4,15,87,7,26,0]),([w9,w3,w5,w1,w53,w8,w2],[4,3,1,9,19,2,7,32,0,21,61,88,73,8,17,15])]
noncomputable def stop_G6x16:=[([w48,w6,w4,w0,w2,w7],[88,37,16,10,85,1,13,31,2,0,164,29,59,125,12,8]),([w3,w1,w6,w4,w122,w0,w2],[86,10,20,3,85,2,23,8,16,11,0,14,28]),([w3,w1,w6,w4,w218,w0,w2],[20,23,2,11,1,36,3,47,10,85,27,0,14,86,8,28,37]),([w3,w1,w6,w8,w18,w0,w2],[91,10,1,4,16,36,9,0,3,2,46,15,85,27,8,23,28,106]),([w9,w3,w1,w6,w8,w2],[151,37,1,0,36,9,26,4,8,46,2,126,27,91,32,167]),([w9,w24,w3,w5,w1,w8,w2],[90,1,9,2,21,0,4,3,15,17,87,7,32,37])]
noncomputable def stop_G6x17:=[([w5,w1,w51,w0,w2,w7],[87,86,19,56,28,10,30,2,43,29,3,26,23]),([w25,w5,w1,w4,w0,w2,w19],[87,35,1,19,0,2,31,33,3,10,43,70,20,71,86,60,24,50,23]),([w5,w1,w8,w2,w7,w15],[87,149,89,15,35,2,4,1,27,0,29,19,24,8,28,57,99])]
noncomputable def stop_G6x18:=[([w1,w49,w6,w4,w0,w2],[85,86,94,10,26,12,16,23,2,14,3,27,0]),([w3,w1,w6,w73,w0,w2],[85,88,4,94,12,26,23,2,16,97]),([w3,w1,w6,w61,w0,w2],[85,91,1,2,4,23,12,0,39,3,13,9,30,15,41,26]),([w27,w3,w1,w6,w40,w0,w2],[85,13,2,4,1,11,28,0,36,81,37,14]),([w3,w17,w1,w6,w8,w0,w2],[85,4,46,12,2,1,145,27,16,9,15,0]),([w71,w3,w1,w6,w8,w0,w2],[4,36,3,27,2,12,16,0,85,11,1,10,91,46,15,8,28,75]),([w3,w198,w6,w4,w0,w2],[88,91,10,19,12,1,11,20,2,97,13,36,27]),([w3,w1,w6,w29,w0,w2],[91,10,23,1,11,2,19,4,0,27,16,39,9,97,12]),([w3,w1,w6,w120,w0,w2],[88,91,10,12,8,1,20,11,2,13,97,46])]
noncomputable def stop_G6x19:=[([w43,w1,w6,w4,w0,w2,w7],[85,10,2,1,13,0,86,33,12,29,16,21,9,3]),([w5,w10,w1,w4,w0,w7,w15],[88,10,19,43,11,21,0,3,47,1,42,12,30,14,57,64,45]),([w30,w59,w1,w4,w0,w7],[88,87,8,33,85,29,14,44,10,30,0,12]),([w13,w49,w6,w4,w0,w2],[88,94,14,85,10,12,3,2,41,13,0,21,1,11,27]),([w3,w10,w1,w6,w8,w0,w2],[85,4,1,2,27,11,10,0,144,91,15,40,16,3]),([w1,w49,w36,w4,w0,w2],[88,33,25,26,54,12,29,13,23,1,9,2,43,10,16,41,27,0]),([w5,w13,w1,w49,w8,w0,w2],[3,46,24,85,15,119,30,27,1,87,2,0,9,73]),([w3,w1,w36,w8,w0,w2],[93,91,15,46,2,1,9,10,16,12,39,4,0,27]),([w9,w3,w5,w1,w54,w4,w0],[90,2,9,33,23,21,14,10,62,11,3,17,55,13,40,30,70,46,19,0]),([w3,w59,w1,w8,w0,w2],[93,87,9,14,12,7,2,4,39,16])]
noncomputable def stop_G6x20:=[([w27,w3,w10,w6,w4,w0,w2],[85,2,8,37,10,1,20,13,0,21,29,14,11]),([w9,w64,w3,w5,w1,w4,w0],[90,1,16,23,17,14,24,32,49,21,9,11,13,7,59,64,0]),([w9,w3,w5,w13,w1,w8,w2],[90,1,9,4,30,2,7,0,27,85,87,15,17,96,32]),([w9,w3,w5,w20,w1,w4,w2],[33,3,14,10,9,21,2,1,0,62,19,13,17,30,32]),([w9,w3,w5,w13,w53,w4,w2],[2,9,1,3,21,19,10,14,62,71,73,13,17,59,30,39,15,23,0]),([w9,w91,w3,w5,w1,w8,w2],[89,8,32,26,2,4,5,7,1,96,15,19,36,21,56,0])]
noncomputable def stop_G6x21:=[([w5,w10,w1,w4,w0,w7,w19],[3,10,21,19,1,0,11,93,42,35,12,70,117,14,57,48,31,86,51,13,40]),([w3,w13,w6,w8,w0,w2],[91,85,12,15,41,4,1,10,3,0,36,2,97,11,102,128,27]),([w9,w3,w13,w6,w4,w2],[88,190,10,1,85,3,9,37,20,2,0,13,91,275,62,32]),([w3,w54,w6,w4,w0,w2],[85,86,14,30,37,3,0,20,36,2,8,11]),([w9,w21,w3,w6,w4,w0,w2],[20,3,10,2,1,36,9,0,86,14,41,37,12,32]),([w9,w3,w10,w6,w4,w0,w2],[86,10,3,37,20,2,1,0,21,11,29,80,41,14,23,45]),([w3,w20,w6,w4,w0,w2],[85,20,41,3,12,2,0,30,86,14,21,39]),([w9,w3,w34,w6,w4,w0,w2],[86,10,20,3,2,37,1,23,21,0,85,11,14,41,36,16]),([w3,w194,w6,w4,w0,w2],[88,91,14,10,94,12,20,8,2,97,1,13,11,32])]
noncomputable def stop_G6x22:=[([w5,w1,w51,w0,w7],[186,88,87,85,15,28,19,29,23,16,11,0,1,35,56,3,95]),([w5,w52,w1,w0,w2,w7],[85,86,10,19,3,8,33,0,14,35,2,30,16,1,21,24]),([w5,w44,w1,w0,w2,w7],[85,10,19,53,8,3,0,1,35,14,31,24,33,30,16]),([w3,w1,w206,w6,w4,w0,w2],[91,12,10,1,13,37,11,20,2,0,85,45]),([w5,w1,w35,w8,w0,w2],[90,193,2,15,29,4,24,7,88,16,3,10,8,0]),([w3,w5,w33,w20,w1,w2],[85,7,4,24,3,15,9,2,21,0,30,5,1,14])]
noncomputable def stop_G6x23:=[([w3,w1,w6,w8,w2,w15],[91,37,12,1,47,0,2,11,4,39,3,97,27,8,88,106]),([w250,w5,w1,w4,w0,w2],[90,86,44,30,31,27,35,3,18,2,43,10,57,24]),([w3,w1,w23,w8,w0,w2],[93,39,15,2,7,17,3,61,16,0,9,30,8,1,42]),([w3,w5,w1,w267,w8,w0,w2],[90,15,4,9,39,24,7,87,2,3,26,95,8,27]),([w5,w1,w4,w0,w279,w2],[87,86,44,16,10,27,54,3,18,2,43,30,17,34,23]),([w71,w31,w3,w5,w1,w0,w2],[4,26,14,5,9,17,2,10,11,85,28,0,38,7,53,13,24,49])]
noncomputable def stop_G6x24:=[([w5,w10,w1,w4,w69,w0,w7],[3,10,21,1,13,42,16,33,48,40,0,12,14,86,85,23,8,19,11,51]),([w97,w5,w1,w4,w0,w2,w7],[87,86,19,10,33,16,3,31,1,2,0,43,23]),([w5,w1,w259,w4,w0,w2],[90,86,44,16,10,27,54,3,29,2,43,30,42,41,23]),([w5,w1,w4,w0,w280,w2],[87,86,44,31,27,35,3,18,2,43,10,30,42,17]),([w5,w17,w1,w82,w8,w0,w2],[3,7,17,85,194,15,52,5,1,2,0,9,26,29,53]),([w5,w1,w82,w8,w0,w2],[90,194,7,17,29,2,4,16,15,88,3,10,8,0]),([w3,w17,w1,w66,w8,w0,w2],[93,4,7,115,12,2,9,5,3,36,1,0]),([w3,w1,w66,w8,w0,w2],[93,39,15,12,3,7,2,61,16,0,9,30,5,1]),([w3,w5,w1,w8,w275,w0,w2],[85,89,7,15,4,2,3,95,5,9,30,36,1]),([w3,w5,w1,w8,w273,w0,w2],[89,23,15,26,4,2,39,9,8,95,152,5,1,28])]
noncomputable def stop_G6x25:=[([w30,w25,w5,w4,w0,w7],[85,87,19,14,8,29,35,3,21,12,56,40,1]),([w5,w1,w272,w0,w2,w7],[87,86,19,56,28,35,3,29,2,43,10,30,23]),([w46,w25,w5,w1,w4,w0,w2],[87,16,24,1,33,50,2,31,86,85,35,13,0,19,10,65,3,32]),([w27,w9,w3,w1,w6,w4,w0],[20,2,10,23,85,37,11,1,36,0,41,9,46,32,66,14,16,3]),([w3,w10,w1,w23,w8,w0,w2],[93,4,1,8,114,10,0,2,9,7,15,20,36,21,11])]
noncomputable def stop_G6x26:=[([w21,w5,w48,w4,w0,w2,w7],[93,87,69,1,31,19,3,16,10,13,14,24,2]),([w1,w23,w4,w0,w2,w7],[88,26,37,21,8,1,85,10,29,2,43,31,16,42,0,45,35]),([w238,w5,w4,w0,w2,w7],[85,87,31,35,69,19,1,29,14,3]),([w3,w13,w6,w4,w2,w15],[88,91,10,12,1,27,66,20,2,13,97,37,8,62]),([w249,w5,w1,w4,w0,w2],[87,86,19,10,9,14,44,39,30,2,43,23,26,27,24,40]),([w3,w5,w135,w1,w0,w2],[86,192,279,30,14,43,24,46,2,8,3,13,16,21,85,9,0]),([w5,w10,w1,w35,w8,w0,w2],[90,1,3,27,113,30,193,0,15,2,7,24,4,28,11]),([w154,w3,w5,w1,w0,w2],[88,87,15,44,10,19,4,30,7,61,39,56,5,55,0]),([w176,w5,w1,w8,w0,w2],[85,90,35,31,24,23,18,3,5,4,2]),([w3,w5,w33,w1,w0,w2],[85,7,4,24,3,52,2,9,5,0,21,30,1,15,16])]
noncomputable def stop_G6x27:=[([w5,w1,w4,w18,w7,w19],[87,269,95,35,1,27,0,14,51,8,29,10,19,71,28,57,50]),([w9,w3,w13,w6,w4,w0,w2],[88,91,14,36,10,1,20,2,0,85,9,41,21,37]),([w3,w10,w6,w8,w0,w2],[130,0,10,15,1,8,3,4,85,11,36,41,2,144]),([w3,w34,w6,w4,w0,w2],[88,94,37,10,23,20,16,21,0,11,2,13,39,14,1,27]),([w9,w3,w5,w1,w73,w2],[87,86,44,8,15,4,19,39,13,2,27,43,3,26,17,32,0]),([w131,w3,w5,w1,w26,w8,w2],[153,26,21,2,1,89,39,3,7,5,4,15,9,95,0]),([w9,w3,w5,w1,w120,w2],[87,86,44,8,33,19,14,39,13,2,27,43,49,46,3,26,17])]
noncomputable def stop_G6x28:=[([w21,w6,w4,w0,w2,w7],[85,14,8,10,35,37,1,0,29,86,2,12,59]),([w10,w6,w4,w0,w2,w7],[88,37,10,3,85,1,13,2,0,31,110,45,59,29,8]),([w5,w1,w4,w0,w2,w283],[87,86,44,10,27,35,14,3,29,2,43,30,42,68,64,23]),([w30,w5,w48,w4,w0,w7],[87,86,8,19,24,10,31,30,11,40,14,29,3,42,26,74]),([w5,w1,w26,w8,w0,w7],[89,264,15,40,29,0,16,2,3,24,4,87,1,27,8,99,57,28]),([w38,w5,w1,w4,w18,w7],[87,270,95,31,35,1,92,0,13,8,10,29,19,65,50]),([w27,w3,w13,w6,w4,w0,w2],[88,20,10,2,36,27,0,13,11,86,14,12,80,52,37]),([w58,w3,w10,w4,w0,w2],[88,94,37,10,26,45,85,8,11,0,2,20,14,52,41]),([w3,w59,w1,w51,w0,w2],[87,86,44,10,28,9,14,39,30,2,4,40,26,74,0])]
noncomputable def stop_G6x29:=[([w14,w5,w10,w1,w4,w0,w7],[86,10,185,19,40,11,0,16,3,48,1,24,21,14,23,64]),([w5,w1,w4,w18,w7,w15],[87,88,31,1,27,29,66,43,30,13,45,57,49]),([w9,w5,w1,w4,w69,w7],[87,271,95,1,42,13,14,26,40,19,23,10,29,86,32,0]),([w21,w3,w6,w8,w0,w2],[85,91,15,11,4,41,102,2,3,0,1,10,39,12,8]),([w14,w3,w1,w6,w4,w0,w2],[86,10,20,16,37,2,85,23,3,40,0,1,12,14]),([w92,w3,w1,w6,w4,w0,w2],[86,10,20,37,16,2,85,23,9,0,36,1,12,14,41]),([w91,w3,w1,w6,w8,w0,w2],[2,46,4,8,12,27,3,16,115,23,10,21,1,36,83,9,13]),([w31,w3,w6,w8,w0,w2],[85,11,4,2,46,15,3,0,102,83,8,39,12]),([w9,w3,w1,w36,w4,w0,w2],[86,10,33,3,19,93,2,14,9,1,23,0,12,36,41,16])]
noncomputable def stop_G6x30:=[([w3,w39,w6,w4,w0,w2],[88,94,14,10,3,41,11,0,20,2,8,13,39,36,52,37,12,1]),([w10,w35,w6,w4,w0,w2],[88,94,37,10,45,3,125,1,0,2,13,41,11,14,29,12,20,8]),([w30,w3,w1,w6,w8,w0,w2],[2,4,10,27,40,1,8,11,0,114,12,14,36,79,16,3,28]),([w87,w3,w1,w6,w4,w0,w2],[20,10,36,37,23,1,13,0,85,3,47,86,9,8,12,29,14,41]),([w3,w17,w6,w8,w0,w2],[277,12,85,15,46,3,0,4,2,1,36,145,11,8]),([w42,w3,w1,w6,w8,w0,w2],[4,2,36,3,46,16,0,9,88,27,10,85,12,15,8,23,75]),([w9,w3,w1,w6,w8,w0,w2],[91,10,1,4,16,2,36,9,0,46,85,8,15,23,37]),([w9,w3,w53,w6,w4,w0,w2],[20,3,10,21,1,36,37,0,2,23,86,79,29,41,16,32])]
noncomputable def stop_G6x31:=[([w9,w21,w5,w1,w4,w0,w7],[3,10,23,2,24,1,16,0,86,14,19,12,29,40,77]),([w9,w5,w10,w1,w4,w0,w7],[86,10,19,3,40,2,48,0,9,1,24,21,129,30,70,14,23,64]),([w5,w20,w1,w4,w2,w7],[85,86,10,19,3,8,35,33,0,14,2,21,24,1]),([w5,w22,w1,w4,w2,w7],[85,3,8,19,14,35,31,10,0,1,24,65]),([w9,w5,w34,w1,w4,w0,w7],[86,10,23,19,3,2,0,9,21,1,24,34,96,30,70,20,14]),([w3,w1,w6,w51,w0,w2],[85,88,4,94,26,2,30,37,16,0,28,23,15,11]),([w43,w3,w1,w6,w8,w2],[85,91,13,2,4,23,12,0,36,26,9,27,10,16,21,41]),([w3,w1,w6,w40,w0,w2],[85,13,2,4,1,11,0,39,3,81,28,37,23,15]),([w27,w3,w1,w6,w8,w0,w2],[85,2,1,4,27,11,0,36,112,9,10,91,14,16,3]),([w3,w5,w20,w1,w8,w2],[85,7,4,24,3,90,2,54,9,21,5,26,1,0])]
noncomputable def stop_G6x32:=[([w9,w5,w13,w1,w4,w7],[88,129,42,10,1,62,0,19,13,14,26,2,35,29,32,64]),([w5,w1,w54,w4,w0,w7],[85,86,10,19,16,8,35,33,0,14,11,3,21,1,24]),([w46,w5,w10,w1,w4,w0,w7],[3,10,21,24,16,48,11,13,0,85,1,86,19,40,42,35,14,57,31,8,50]),([w132,w3,w13,w4,w0,w2],[88,97,94,14,10,12,85,3,20,21,52,27,55,62]),([w3,w1,w6,w4,w0,w2,w124],[20,37,1,10,13,2,23,86,36,3,9,0,14,41,85,12]),([w14,w3,w5,w1,w8,w2],[152,131,27,19,1,90,7,61,15,11,9,2,0,21,32,16,148,4,8])]
noncomputable def stop_G6x33:=[([w1,w137,w6,w4,w0,w2,w7],[85,13,1,10,37,163,29,0,3,35,2,8]),([w1,w6,w4,w18,w0,w7],[88,8,23,10,3,1,0,2,29,13,258,12,16,35,107,91]),([w21,w3,w6,w4,w18,w0,w2],[91,86,10,14,36,3,8,0,20,1,2,41,28,37]),([w43,w3,w10,w6,w4,w0,w2],[85,2,10,11,20,36,41,0,1,13,86,45,52]),([w3,w52,w6,w0,w2],[85,3,20,8,2,41,12,21,0,86,14,10,37]),([w9,w24,w3,w6,w4,w0,w2],[20,3,10,45,2,0,1,36,37,21,23,13,79,29,41,32]),([w3,w59,w10,w4,w0,w2],[87,86,19,10,45,14,3,2,20,39,30,8,44,94,17,0]),([w3,w5,w1,w67,w51,w0,w2],[88,4,26,56,23,39,2,11,9,28,27,10,0]),([w3,w5,w52,w1,w0,w2,w15],[88,3,33,14,47,10,2,17,0,19,45,24,15,55,46]),([w3,w5,w17,w1,w0,w2,w70],[4,9,15,24,8,2,55,1,0,10,30,5,20,17,47,39,19,53,13,7])]
noncomputable def stop_G6x34:=[([w10,w1,w6,w4,w0,w7],[85,86,10,37,26,8,1,11,110,16,40,0,12,21,35]),([w1,w6,w4,w69,w0,w2,w7],[1,10,29,16,13,12,9,33,86,85,8,0,14,59,35,37,2,51,23]),([w3,w20,w6,w4,w2],[85,2,3,8,20,62,12,21,0,10,86,37,53]),([w9,w3,w1,w28,w6,w4,w2],[20,10,1,13,23,85,36,37,16,47,141,51,12,29,19,41,3,32,0]),([w153,w3,w1,w6,w8,w0,w2],[85,2,46,4,12,36,1,3,102,26,21,27,9,0]),([w3,w1,w6,w26,w8,w0,w2],[4,36,3,2,46,16,0,85,1,27,106,9,15,8,23,12,28,55]),([w148,w3,w1,w6,w4,w0,w2],[86,10,20,85,8,2,23,13,26,0,36,52,41,3,66]),([w3,w1,w23,w4,w0,w2,w15],[88,33,26,36,45,47,2,10,17,0,19,42,55,40]),([w3,w5,w1,w26,w140,w0,w2],[89,7,26,4,28,39,53,5,30,61,9,10,2,15,19,0]),([w42,w91,w3,w5,w1,w0,w2],[89,23,4,2,3,39,21,5,8,9,13,6,63,15,0])]
noncomputable def stop_G6x35:=[([w3,w1,w265,w6,w4,w0,w2],[86,10,20,8,2,12,11,13,1,97,36,32]),([w9,w3,w5,w10,w1,w8,w2],[90,1,9,4,21,19,0,2,87,11,7,96,32]),([w9,w3,w5,w34,w1,w8,w2],[2,3,1,19,4,7,32,9,0,21,5,8,69,11,198,15])]
noncomputable def stop_G6x36:=[([w5,w1,w85,w0,w2,w7],[85,87,35,31,8,19,1,29,14,3]),([w5,w1,w73,w0,w2,w7],[87,86,15,13,35,3,29,27,2,43,10,30,42,31,23,0]),([w5,w1,w4,w0,w226,w7],[87,86,44,23,10,21,27,30,35,3,29,2,14,43]),([w5,w1,w4,w0,w227,w7],[85,87,47,45,8,19,29,35,59,55,0]),([w251,w1,w4,w0,w2,w7],[87,86,44,10,8,35,21,3,2,43,29,30,14,64,40]),([w5,w17,w1,w8,w0,w2,w7],[3,24,4,15,0,2,85,8,1,27,87,118,26,12,20,29,53,14]),([w5,w1,w29,w0,w2,w7],[87,95,150,27,1,35,15,2,4,0,29,10,19,24,23]),([w5,w1,w120,w0,w2,w7],[87,86,31,13,35,3,29,27,2,43,10,30,14,42,49,23]),([w5,w258,w4,w0,w2,w7],[87,86,44,31,35,27,3,29,2,59,10,30,41]),([w5,w1,w121,w0,w2,w7],[87,95,273,27,1,35,14,21,2,4,0,29,10,19,24,23]),([w5,w1,w68,w0,w2,w7],[87,274,89,15,35,60,2,13,0,1,8,29,16,10,24,23]),([w3,w1,w28,w6,w8,w0,w2],[85,91,4,1,23,2,12,128,36,16,47,41,0]),([w3,w5,w10,w1,w84,w0,w2],[90,1,44,9,4,30,8,87,15,0,7,281,37,17]),([w3,w5,w10,w1,w29,w0,w2],[90,1,44,9,4,30,8,87,15,0,7,150,37,17]),([w101,w3,w5,w1,w8,w0,w2],[4,9,15,85,24,90,2,26,8,14,5,1,0,7,17,53,28,75]),([w152,w3,w5,w1,w8,w0,w2],[285,7,2,4,93,39,5,1,3,8,23,11,15,87,9,26,38,28,0]),([w3,w5,w111,w1,w8,w0,w2],[4,9,7,2,93,21,11,8,5,1,10,23,0,20,196,6,15,19]),([w3,w5,w34,w1,w8,w0,w2],[4,9,7,2,93,21,16,11,0,1,10,5,23,199,15,69,19]),([w5,w1,w260,w4,w0,w2],[90,86,94,44,10,30,27,14,29,3,26,17,18]),([w164,w3,w5,w1,w29,w0,w2],[89,7,26,5,4,2,15,88,11,3,70,17,19,0])]
noncomputable def stop_G6x37:=[([w25,w5,w1,w4,w18,w0,w7],[87,88,1,35,27,31,0,3,10,13,69,19,57,50]),([w9,w46,w5,w1,w4,w7],[87,272,95,42,62,14,13,1,0,19,3,30,32,86,23,29]),([w9,w21,w3,w5,w1,w8,w2],[87,9,1,2,4,19,15,0,8,16,7,69,17,62]),([w9,w31,w3,w5,w1,w8,w2],[2,3,5,7,4,85,26,0,15,88,9,19,17,39,87,38,32,49]),([w5,w1,w8,w0,w41,w2],[87,199,15,2,18,4,7,24,88,16,3,10,8,0])]
noncomputable def stop_G6x38:=[([w5,w1,w199,w4,w0,w2,w7],[85,3,13,10,19,14,1,35,31,16,8,0]),([w5,w10,w1,w4,w0,w57,w7],[88,10,16,40,21,11,3,0,1,19,42,12,29,57,48,64]),([w14,w5,w1,w4,w0,w7],[261,185,14,23,86,31,16,11,10,35,0,24,19,1,85]),([w147,w5,w1,w4,w0,w7],[88,87,8,23,29,52,24,42,10,30,27,40,14,51,0]),([w3,w13,w1,w6,w8,w0,w2],[85,4,40,12,2,1,188,16,36,27,9,0]),([w3,w10,w6,w4,w0,w2,w15],[88,20,3,1,45,37,10,0,2,29,80,11,14,12,41]),([w1,w28,w6,w56,w4,w0,w2],[85,1,10,23,12,29,127,16,47,59,41,9,13,0]),([w1,w35,w23,w4,w0,w2],[88,33,25,26,31,8,29,42,40,9,1,2,43,10,16,45,11,0]),([w24,w3,w5,w1,w8,w2,w15],[90,1,4,9,15,87,0,3,19,2,89,11,24,17,8,5,28,32]),([w3,w5,w1,w26,w8,w2,w15],[90,132,15,89,9,8,39,3,26,4,2,5,28,7,0])]
noncomputable def stop_G6x39:=[([w9,w1,w6,w4,w0,w2,w7],[86,10,3,33,2,37,85,0,29,1,9,12,14,16,23]),([w243,w1,w4,w0,w2,w7],[93,87,35,27,31,1,19,29,3,16]),([w5,w1,w4,w0,w281,w2],[87,86,44,16,31,3,18,2,43,10,30,8,19,42,17]),([w5,w1,w8,w138,w0,w2],[90,284,15,2,18,4,24,88,7,16,3,10,8,0])]
noncomputable def stop_G6x40:=[([w27,w1,w6,w4,w0,w2,w7],[85,86,10,37,8,26,1,0,29,14,13,2]),([w143,w5,w1,w4,w0,w7],[88,87,23,14,24,29,27,44,42,10,30,40,21,8,147,0]),([w5,w13,w1,w4,w2,w7,w19],[3,10,14,1,19,35,13,0,24,51,27,175,37,29,8,48,71,85,66]),([w38,w5,w13,w1,w4,w2,w7],[3,10,1,19,14,92,27,85,24,33,65,0,37,30,12,50,48]),([w145,w5,w1,w4,w0,w7],[85,87,89,14,40,19,8,9,1,21,29,30]),([w5,w1,w4,w0,w219,w7],[87,86,23,45,16,3,29,13,27,2,10,30,43,42,19,40]),([w21,w5,w1,w8,w0,w2,w7],[87,1,16,24,61,10,2,3,15,0,27,12,64,28,8,23]),([w30,w5,w1,w8,w0,w7],[87,118,40,42,14,29,88,11,33,0,3,105,27,8,26,10]),([w31,w5,w1,w8,w0,w2,w7],[26,24,4,2,15,3,0,88,8,27,10,29,87,12,20,56,14,23]),([w42,w5,w1,w8,w0,w7],[87,265,89,4,2,15,9,0,24,111,30,27,21,29,20,8,19]),([w9,w5,w1,w8,w0,w7],[87,96,89,4,2,15,16,0,42,1,21,8,29,30,20,19]),([w9,w5,w1,w8,w2,w7],[87,96,1,21,35,4,2,19,89,0,8,15,27,29,32]),([w5,w1,w49,w8,w0,w2],[90,119,85,46,54,24,29,16,4,3,2,1,0]),([w3,w13,w1,w36,w8,w0,w2],[93,91,46,4,12,1,2,9,97,16,0]),([w3,w5,w39,w1,w8,w0,w2],[90,1,4,9,15,30,8,87,0,46,2,93,119,27,24,28,11]),([w5,w1,w261,w4,w0,w2],[90,86,44,31,3,16,29,2,43,10,30,8,19,42,11]),([w3,w5,w10,w1,w8,w57,w2],[90,1,4,9,27,19,0,87,280,7,15,2,17,28,11]),([w63,w3,w5,w1,w4,w0,w2],[86,10,33,3,19,2,47,45,23,0,1,11,14,30]),([w3,w5,w1,w209,w0,w2],[87,283,61,5,53,7,30,24,14,3,4,28,1,39,2,26,0]),([w3,w5,w33,w1,w8,w0,w2],[4,9,24,7,2,15,21,26,88,8,5,0]),([w106,w5,w1,w8,w0,w2],[89,90,197,61,15,5,26,1,17,4,0,39,10,2,8,11,88]),([w3,w5,w186,w1,w8,w0,w2],[89,7,93,26,14,4,2,24,197,8,5,28,0]),([w3,w5,w190,w1,w29,w0,w2],[153,5,26,24,7,4,19,2,15,0,95,150,70,10])]
noncomputable def stop_G6x41:=[([w1,w28,w6,w4,w0,w2,w7],[85,1,2,10,13,0,86,12,160,29,3,47,16,33]),([w1,w77,w6,w4,w0,w7],[85,86,10,37,47,35,8,33,108,11,0,29,3,12,1]),([w46,w1,w6,w4,w0,w2,w7],[10,29,3,12,16,1,13,0,85,2,86,8,35,37,33,14,65,57]),([w181,w1,w4,w0,w2,w7],[87,86,37,21,35,33,3,2,10,29,30,13,27,52,23]),([w5,w10,w1,w8,w0,w2,w7],[87,1,8,9,30,0,85,15,2,61,140,27,64]),([w21,w5,w1,w4,w0,w41,w2],[87,86,16,10,33,2,3,24,1,44,14,41,8,17,0]),([w14,w3,w5,w10,w1,w8,w2],[4,3,1,19,8,2,11,0,27,87,7,131,9,152,32,41,15]),([w3,w5,w20,w1,w4,w2,w15],[88,33,3,14,10,19,17,2,47,0,21,9,24,30,45,1,62]),([w9,w3,w5,w17,w1,w8,w2],[2,3,5,7,85,4,0,15,1,9,90,17,151,96,26,39,19,53,32]),([w9,w71,w3,w5,w1,w8,w2],[90,89,154,9,21,1,26,14,7,36,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BL stop_G6x9)))) (BN (BN (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BL stop_G6x12)) (BN (BL stop_G6x13) (BL stop_G6x14))) (BN (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BN (BL stop_G6x17) (BL stop_G6x18))) (BN (BL stop_G6x19) (BN (BL stop_G6x20) (BL stop_G6x21)))))) (BN (BN (BN (BN (BL stop_G6x22) (BL stop_G6x23)) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BL stop_G6x26))) (BN (BN (BN (BL stop_G6x27) (BL stop_G6x28)) (BL stop_G6x29)) (BN (BN (BL stop_G6x30) (BL stop_G6x31)) (BL stop_G6x32)))) (BN (BN (BL stop_G6x33) (BL stop_G6x34)) (BN (BN (BN (BL stop_G6x35) (BL stop_G6x36)) (BN (BL stop_G6x37) (BL stop_G6x38))) (BN (BN (BL stop_G6x39) (BL stop_G6x40)) (BL stop_G6x41))))))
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
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LL stop_B stop_W stop_I5 stop_C6x9)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LL stop_B stop_W stop_I5 stop_C6x12)) (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18))) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21)))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LL stop_B stop_W stop_I5 stop_C6x26))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28)) (LL stop_B stop_W stop_I5 stop_C6x29)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LL stop_B stop_W stop_I5 stop_C6x31)) (LL stop_B stop_W stop_I5 stop_C6x32)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x35) (LL stop_B stop_W stop_I5 stop_C6x36)) (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)) (LL stop_B stop_W stop_I5 stop_C6x41))))))
noncomputable def stop_G7x0:=[([w143,w3,w5,w1,w4,w0,w2],[87,86,235,44,27,10,93,0,2,94,85,43,39,52,30,21,8,24,29,74]),([w145,w3,w5,w1,w4,w0,w2],[85,87,9,21,19,8,43,1,2,30,36,73,0]),([w30,w24,w3,w5,w4,w0,w2],[85,87,86,14,9,45,26,19,10,8,93,39,40,2,33,78,0]),([w30,w3,w5,w1,w8,w0,w2],[87,144,61,27,93,40,14,39,0,2,33,26,1,114,8,9,11,89,74]),([w24,w3,w5,w1,w8,w0,w2],[85,2,9,0,24,16,21,23,87,61,45,113,1,8,89,92,64,74]),([w3,w5,w1,w26,w8,w0,w2],[181,245,39,88,14,0,40,89,61,87,16,2,3,8,21,85,23,101,33,1,55]),([w42,w3,w5,w1,w8,w0,w2],[87,247,61,21,40,2,14,0,9,104,27,26,10,126,89,85,33,23,36,8,75]),([w9,w3,w5,w1,w8,w0,w2],[87,146,61,21,1,2,9,14,0,23,89,16,104,10,126,92,85,33,36,40]),([w3,w5,w198,w1,w4,w0,w2],[88,92,253,94,24,10,19,43,26,0,2,86,59,93,27])]
noncomputable def stop_G7x1:=[([w1,w6,w4,w0,w2,w7],[217,85,0,86,16,76,13,58,67,35,1,2,133,72,33,8]),([w64,w3,w5,w1,w4,w0,w2],[86,236,171,237,54,21,26,0,43,24,30,2,93,16,90,94,44,8,49]),([w3,w5,w1,w54,w4,w0,w2],[85,86,10,33,16,0,19,2,9,54,21,90,8,11]),([w14,w3,w5,w1,w4,w0,w2],[179,177,178,86,14,23,90,11,33,16,44,0,9,21,10,2,1,85]),([w24,w3,w5,w1,w4,w0,w2,w15],[90,88,1,33,0,45,2,26,47,87,10,173,19,11,24,57,23]),([w91,w3,w5,w1,w8,w0,w2],[89,145,244,23,93,40,27,0,26,2,33,39,1,115,8,21,87,9,56]),([w3,w5,w1,w8,w2,w15],[92,250,24,87,21,0,61,9,1,19,2,27,14,89,26,11,8,139,101,33,36]),([w147,w3,w5,w1,w4,w0,w2],[88,87,94,33,8,23,10,93,85,43,39,52,30,27,0,2,86,14,66])]
noncomputable def stop_G7x2:=[([w43,w3,w1,w6,w4,w0,w2],[85,91,40,2,0,33,1,30,13,9,26,36,102,16,86,42,21]),([w3,w5,w13,w1,w8,w0,w2],[92,128,40,85,24,61,0,100,26,87,45,2,1,9,27,89,33,10]),([w3,w5,w20,w1,w4,w0,w2],[85,26,2,14,23,24,10,0,21,9,33,86,87,16]),([w3,w5,w194,w1,w4,w0,w2],[88,92,256,94,24,10,33,16,8,2,9,86,93,62,0])]
noncomputable def stop_G7x3:=[([w5,w1,w4,w0,w62,w2,w7],[85,87,16,43,21,8,9,58,0,52,39,73,54,161,1,13]),([w30,w5,w1,w4,w0,w2,w7],[87,86,110,109,8,33,58,0,85,30,21,39,27,43,78]),([w24,w5,w1,w4,w0,w2,w7],[85,86,26,30,0,58,8,120,1,87,21,16,35,33,2,109,78,42]),([w25,w5,w1,w4,w0,w2,w7],[85,35,0,30,13,87,58,1,16,31,86,105,42,33,98,64,8]),([w5,w1,w4,w18,w0,w7],[221,111,87,86,48,8,0,23,16,92,39,35,42,31,30,1,99,66]),([w9,w5,w1,w4,w0,w2,w7],[87,124,99,43,86,0,21,2,54,9,1,33,16,58,85,42,39,30,49,23]),([w90,w5,w1,w4,w0,w2,w7],[89,86,223,30,54,43,16,2,111,21,39,58,122,64,8,13,49,57,0]),([w46,w5,w1,w4,w0,w2,w7],[87,89,227,54,16,0,1,13,31,111,42,8,2,85,86,58,98,33,39,35,30,65,57]),([w3,w5,w1,w51,w0,w2],[240,180,88,85,39,14,90,44,11,23,0,43,16,28,9,1,2,31,33])]
noncomputable def stop_G7x4:=[([w5,w48,w1,w4,w0,w2,w7],[86,163,219,58,30,0,85,87,43,42,8,31,16,35,2,120,59,1]),([w24,w3,w6,w4,w0,w2],[85,21,30,2,0,26,86,23,39,57,59,112,45,58,80,78,8])]
noncomputable def stop_G7x5:=[([w5,w13,w1,w4,w0,w2,w7],[86,160,161,0,87,33,27,72,16,85,54,2,35,67,73,48,1]),([w5,w10,w1,w4,w0,w7],[108,105,86,0,58,85,48,8,26,31,67,40,72,16,109,1,11,84,35]),([w3,w5,w1,w4,w0,w2,w226],[87,86,19,21,33,10,9,26,44,39,30,27,2,43,23,52,24,0]),([w3,w5,w1,w4,w0,w2,w227],[85,87,45,47,44,8,10,2,39,0,26,43,1]),([w3,w5,w10,w1,w4,w0,w57,w2],[86,90,19,239,0,87,10,2,33,40,16,45,9,24,143,11]),([w14,w3,w5,w10,w1,w4,w0,w2],[86,10,177,178,19,0,33,16,87,9,2,45,1,40,11,23,48]),([w3,w5,w1,w4,w277,w0,w2],[85,87,86,10,24,9,14,23,27,26,2,43,39,41,0]),([w3,w5,w1,w4,w220,w2],[85,92,47,45,10,44,39,26,8,2,1,24,0])]
noncomputable def stop_G7x6:=[([w3,w1,w77,w6,w4,w0,w2],[85,86,30,33,2,11,0,58,47,121,9,39,26,91,1,8]),([w3,w1,w6,w4,w0,w2,w15],[91,165,33,24,86,0,11,2,30,58,1,85,213,16,39,106,47,66]),([w3,w5,w1,w4,w0,w219,w2],[87,86,21,10,13,9,92,27,26,2,43,39,30,0,52,69,19,23]),([w9,w21,w3,w5,w1,w4,w0,w2],[87,9,33,1,2,0,16,10,23,86,54,19,85,24,48,49]),([w9,w3,w5,w10,w1,w4,w0,w2],[90,86,33,10,19,0,2,9,21,26,1,11,87,40,141,70,23]),([w3,w5,w1,w8,w140,w0,w2],[85,89,40,26,2,27,61,39,0,21,9,30,53,14,1,87]),([w9,w3,w5,w34,w1,w4,w0,w2],[87,86,33,30,19,2,9,21,0,1,23,85,11,146,70,40])]
noncomputable def stop_G7x7:=[([w5,w1,w4,w69,w0,w2,w7],[87,89,224,1,35,54,13,43,122,0,21,8,33,39,16,30,86,85,42,58,2,51]),([w3,w1,w6,w8,w0,w2],[229,85,0,11,36,9,16,23,2,1,33,27,91,157,30,42,8]),([w3,w1,w6,w4,w18,w0,w2],[86,230,231,26,36,10,0,8,2,33,40,13,212,85,16,106,91,23,1,66]),([w3,w5,w1,w4,w18,w2,w15],[87,86,21,10,13,9,27,2,43,30,39,26,0,14,19,44,66,69,24,23]),([w9,w90,w3,w5,w1,w4,w2],[87,88,14,8,19,43,39,44,2,49,62,27,10,30,0,24,23])]
noncomputable def stop_G7x8:=[([w3,w13,w6,w4,w0,w2],[228,102,86,23,0,85,26,57,59,30,2,103,11,39,134,1,91,54,82,42,13,27]),([w16,w3,w1,w6,w4,w0,w2],[85,86,91,33,30,2,40,16,103,23,42,21,9,27,0]),([w3,w10,w1,w6,w4,w0,w2],[85,86,30,33,26,2,58,0,138,40,16,9,91,21,8,11]),([w5,w13,w1,w49,w4,w0,w2],[86,127,168,159,23,26,10,24,85,45,89,0,16,1,9,54,73,27]),([w3,w1,w36,w4,w0,w2],[93,39,45,33,23,86,10,24,26,2,0,103,70,43,170,27,91]),([w9,w3,w5,w13,w1,w4,w2],[86,175,141,174,10,19,26,54,0,33,9,92,2,85,1,23,44,49,48]),([w3,w5,w10,w4,w0,w2,w125],[87,86,19,10,9,14,44,26,39,2,43,30,8,48,68,21,31,24,40,0]),([w3,w59,w1,w4,w0,w2],[93,2,90,33,40,16,12,14,9,39,8,0,44,1])]
noncomputable def stop_G7x9:=[([w228,w5,w1,w4,w0,w2,w7],[87,86,164,220,8,58,85,43,30,21,0,31,39,27,64]),([w38,w5,w1,w4,w0,w2,w7],[87,226,89,31,35,1,58,0,92,43,85,86,13,39,16,30,73,42,33,65]),([w5,w1,w35,w4,w0,w2],[176,143,90,86,40,19,24,33,31,16,8,45,85,2,0,29,9,10,94,98]),([w3,w1,w23,w4,w0,w2],[93,39,45,33,8,9,16,40,2,0,86,11,10,37,42]),([w30,w3,w5,w10,w4,w0,w2],[87,86,93,33,10,44,31,9,14,16,8,30,0,2,21,43,39,94]),([w30,w3,w59,w1,w4,w0,w2],[93,87,86,10,33,8,0,2,30,19,94,85,36,14,70]),([w3,w5,w1,w4,w122,w0,w2],[87,241,242,43,23,14,94,11,2,16,0,8,9,39,33,30,85]),([w3,w5,w1,w8,w18,w0,w2],[87,249,61,14,104,9,39,92,2,0,30,1,40,27,23,33,26,85,8,89,101])]
noncomputable def stop_G7x10:=[([w5,w1,w4,w18,w0,w2,w7],[87,86,21,13,67,2,43,30,27,92,26,39,9,0,52,69,64,58]),([w21,w3,w5,w1,w4,w18,w0,w2],[87,86,10,33,16,9,92,2,54,0,1,23,48,8,28,19]),([w5,w10,w1,w35,w4,w0,w2],[86,176,143,94,19,10,90,120,0,16,45,93,9,48,40,33,2,8,11]),([w3,w10,w1,w23,w4,w0,w2],[93,86,10,33,37,26,0,121,94,9,16,2,36,8,11,40]),([w176,w5,w1,w4,w0,w2],[85,2,90,14,16,8,43,9,21,23,24,19,64,98,36,1,0]),([w3,w5,w52,w1,w0,w2],[85,26,30,2,14,86,24,21,23,0,33,9,19,16,8]),([w9,w3,w5,w1,w4,w18,w2],[87,86,10,8,14,33,30,92,39,13,2,27,43,23,3,26,44,19,41,0]),([w175,w5,w1,w4,w0,w2],[92,255,148,86,14,16,33,44,24,10,11,8,21,98,36,12,55,0])]
noncomputable def stop_G7x11:=[([w21,w3,w6,w4,w0,w2],[85,59,26,30,11,2,1,0,54,8,23,102,91,58,39,42,9]),([w3,w10,w6,w4,w0,w2],[125,112,86,0,58,45,85,30,13,59,26,11,2,1,39,138,40,82,8]),([w3,w5,w1,w4,w0,w2,w282],[87,86,44,45,10,27,9,26,39,2,43,30,57,24,169,23,0]),([w9,w3,w5,w13,w1,w4,w0,w2],[90,86,92,10,0,85,33,2,16,9,23,54,1,124,19,48,174]),([w3,w5,w1,w8,w0,w2,w125],[85,87,9,2,33,27,1,24,26,39,14,23,41,21,89,40,0]),([w3,w5,w1,w8,w0,w2,w70],[89,87,246,27,31,2,47,61,0,123,8,57,39,30,11,85,55,1,23]),([w9,w3,w5,w1,w8,w2],[147,146,87,0,21,1,9,101,61,14,2,27,19,40,92,8,23,33,36,26])]
noncomputable def stop_G7x12:=[([w5,w1,w4,w0,w2,w7,w125],[87,86,58,33,67,27,30,52,39,35,9,2,42,43,48,21,23,109]),([w5,w1,w4,w0,w2,w7,w15],[87,222,89,45,33,2,35,0,86,58,47,99,39,1,30,42,85,57]),([w30,w3,w1,w6,w4,w0,w2],[85,86,33,30,2,26,0,8,40,121,16,11,91,52,9]),([w9,w3,w1,w6,w4,w0,w2],[166,106,0,86,36,26,10,44,40,33,85,2,91,9,1,126,23,16,49]),([w90,w3,w1,w6,w4,w0,w2],[91,86,167,16,33,2,24,0,85,10,8,11,232,44,23,1,13,49]),([w3,w5,w10,w1,w4,w0,w2,w15],[90,86,19,87,10,0,47,2,33,45,26,11,172,24,179,40]),([w9,w24,w3,w5,w1,w4,w0,w2],[90,1,33,9,19,0,21,2,26,45,23,13,24,87,142,40,70,49]),([w5,w1,w4,w18,w0,w41,w2],[87,86,21,13,10,2,43,30,27,92,14,3,29,26,64,44,66,23,122])]
noncomputable def stop_G7x13:=[([w27,w3,w1,w6,w4,w0,w2],[85,2,13,0,30,33,36,8,1,11,86,58,91,112,52,16,26]),([w3,w5,w20,w1,w4,w2],[85,26,2,14,9,21,8,33,23,0,24,86,10,19]),([w9,w3,w5,w1,w53,w4,w0,w2],[87,9,33,1,2,0,21,19,23,3,86,30,24,43,70,142,40,49])]
noncomputable def stop_G7x14:=[([w5,w1,w4,w0,w2,w7,w284],[85,87,35,1,13,58,21,30,137,39,16,59,31,8]),([w5,w1,w4,w0,w2,w7,w19],[87,225,89,0,31,35,58,1,2,98,39,16,30,73,42,86,85,99,51,13,57])]
noncomputable def stop_G7x15:=[([w30,w3,w5,w1,w51,w0,w2],[87,86,180,19,33,28,2,93,9,39,94,26,14,0,31,74])]
noncomputable def stop_G7x16:=[([w5,w1,w8,w0,w2,w7],[140,89,0,30,27,1,54,31,16,2,33,87,35,133,42,92,8,39]),([w3,w13,w1,w6,w4,w0,w2],[85,86,30,33,40,26,2,57,134,16,0,9,42,54,27]),([w3,w1,w28,w6,w4,w0,w2],[85,2,40,1,0,91,33,30,57,103,13,86,47,16,39,42]),([w3,w181,w1,w4,w0,w2],[93,92,21,10,9,37,16,27,39,1,2,24,0]),([w9,w16,w3,w5,w1,w4,w2],[87,86,142,21,27,44,43,19,2,10,13,23,39,30,0,8,24,54,49]),([w21,w3,w5,w1,w8,w0,w2],[85,92,9,1,61,16,11,45,23,87,2,0,100,89,24,8]),([w3,w5,w10,w1,w8,w0,w2],[113,114,0,10,27,1,87,61,85,40,45,9,11,2,16,21,89,33,92,41]),([w31,w3,w5,w1,w8,w0,w2],[85,61,11,26,23,2,14,0,9,100,31,16,89,10,8,87,24,56]),([w5,w1,w4,w0,w41,w2],[251,252,87,86,40,24,44,54,33,16,8,21,98,0,3,29,10,1]),([w3,w5,w34,w1,w4,w0,w2],[88,94,183,10,19,33,23,0,26,2,93,11,9,16,14,21,27])]
noncomputable def stop_G7x17:=[([w3,w5,w1,w4,w0,w224,w2],[85,87,86,10,44,21,9,0,26,39,19,8])]
noncomputable def stop_G7x18:=[([w16,w5,w1,w4,w0,w2,w7],[87,86,162,218,33,0,72,27,85,26,54,39,43,52,69,21,2]),([w21,w5,w1,w4,w0,w2,w7],[85,16,67,8,1,35,58,0,54,2,87,86,45,72,33,9,69]),([w30,w5,w1,w4,w0,w7],[110,109,87,40,8,0,86,42,33,54,16,58,85,105,30,78,35,11,98,1]),([w9,w5,w1,w4,w0,w7],[124,99,87,0,23,2,31,35,42,1,48,49,16,30,111,98,39]),([w5,w1,w49,w4,w0,w2],[127,168,90,40,85,86,24,54,27,21,16,44,0,33,29,9,10,1,2]),([w3,w13,w1,w36,w4,w0,w2],[86,94,170,103,24,10,85,43,2,23,54,91,1,0,169,59,73,27]),([w3,w5,w39,w1,w4,w0,w2],[86,94,233,234,10,0,26,21,54,43,2,93,16,11,23,39,44,24,8]),([w3,w5,w1,w85,w0,w2],[85,92,21,10,9,44,16,54,8,2,1,24,36,0]),([w3,w5,w1,w73,w0,w2],[92,238,86,39,24,85,27,90,43,23,21,52,2,9,26,0,94,33,69]),([w3,w5,w17,w1,w8,w0,w2],[243,115,24,40,85,0,9,14,2,89,27,33,16,1,31,87,53]),([w71,w3,w5,w1,w8,w0,w2],[89,248,182,14,26,27,0,21,2,1,87,181,139,33,9,11,24,85,92,36,8,75]),([w3,w5,w1,w29,w0,w2],[92,254,123,14,40,61,21,0,87,9,2,19,24,26,1,89,10,27,33,36]),([w3,w5,w1,w120,w0,w2],[92,257,88,14,40,24,10,27,39,86,43,26,0,21,2,33,13,3,8])]
noncomputable def stop_G7x19:=[([w5,w10,w1,w4,w0,w2,w7],[86,108,105,58,87,33,0,16,85,8,35,67,45,2,48,31,1]),([w3,w5,w13,w1,w4,w2,w15],[86,92,172,173,45,43,24,30,66,27,26,2,44,19,8,23,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BL stop_G7x7) (BL stop_G7x8)))) (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14)))) (BN (BL stop_G7x15) (BN (BL stop_G7x16) (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BL stop_G7x19))))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LL stop_B stop_W stop_I6 stop_C7x14)))) (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18)) (LL stop_B stop_W stop_I6 stop_C7x19))))))
noncomputable def stop_G8x0:=[([w3,w1,w6,w4,w0,w2],[206,207,0,85,27,40,33,16,2,76,35,1,11,67,158,58,13,72,57]),([w3,w5,w13,w1,w4,w0,w2],[85,159,103,100,86,40,0,92,45,57,16,43,67,27,2,54,33,72,1,73]),([w3,w5,w1,w4,w0,w62,w2],[85,92,47,40,33,31,0,16,2,43,67,1,8,72,76,73,54,52,100,13,58]),([w30,w3,w5,w1,w4,w0,w2],[85,137,138,135,86,0,87,8,40,33,27,54,2,16,11,136,67,92,58,47,76,74]),([w24,w3,w5,w1,w4,w0,w2],[85,2,47,0,67,45,16,86,23,33,57,136,31,35,58,137,52,92,72,1,74,8]),([w9,w3,w5,w1,w4,w0,w2],[98,215,101,87,0,21,54,33,9,40,92,2,1,16,58,85,67,104,23,76,49]),([w90,w3,w5,w1,w4,w0,w2],[92,216,139,86,54,33,16,0,21,8,67,104,9,11,57,2,98,85,123,72,76,1,49])]
noncomputable def stop_G8x1:=[([w5,w1,w4,w0,w2,w7],[204,205,0,27,54,58,31,16,1,35,67,72,2,33,158,76]),([w16,w3,w5,w1,w4,w0,w2],[92,134,208,86,23,33,0,40,2,16,52,85,100,67,31,27,47,72,76,69]),([w21,w3,w5,w1,w4,w0,w2],[85,33,16,67,11,2,0,35,1,54,92,8,23,100,47,58,72,69,45]),([w3,w5,w10,w1,w4,w0,w2],[85,120,121,136,86,0,58,45,40,16,43,67,13,2,35,135,92,31,11,33,1,48,8]),([w3,w5,w1,w4,w0,w2,w125],[85,16,33,67,13,2,87,47,1,58,0,54,23,57,135,72,76,35,48,31,8,92]),([w3,w5,w1,w8,w0,w2],[209,210,0,21,40,54,57,47,2,92,33,27,1,67,157,9,8,72,76,16]),([w3,w5,w1,w4,w18,w0,w2],[122,211,104,86,87,21,0,40,54,43,16,8,92,2,26,52,67,85,23,101,33,76,1,66]),([w3,w5,w1,w4,w0,w2,w15],[92,214,123,45,43,0,87,47,2,1,58,11,57,26,67,101,33,72,76,85,66,13])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BL stop_G8x1))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1))
noncomputable def stop_G9x0:=[([w3,w5,w1,w4,w0,w2],[201,202,203,0,27,45,40,43,57,35,58,1,2,16,67,31,54,33,72,76])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)
def target (x : Fin 6 → Bool) : Bool := (935900986109372584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 17264325969091994101696494487832668328
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨24, by omega⟩ ⟨25, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨25, by omega⟩ ⟨27, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨27, by omega⟩ ⟨63, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨24, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨25, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨27, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨63, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_130920__k12

theorem PEqualNP.Outside.V_meta_130920__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935900986109372584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935900986109372584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130920__k12.Main.upper, PEqualNP.Outside.V_meta_130920__k12.LB.lower⟩
