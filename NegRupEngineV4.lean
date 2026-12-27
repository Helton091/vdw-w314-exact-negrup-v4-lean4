module

import all Init.Data.Nat.Bitwise.Basic

@[expose] public section

namespace NegRupV4

structure S where
  r : Nat
  b : Nat
  v : Nat
  t : Nat
  sym : Bool
  deriving DecidableEq

def add (n : Nat) (s : S) (x : Nat) (p : Bool) : S :=
  let u := Nat.mul 2 x
  let v := Nat.mul 4 x
  let b := Nat.lor (Nat.lor (Nat.lor s.b (Nat.shiftLeft s.r x))
    (Nat.shiftRight (Nat.shiftLeft s.v v) (Nat.mul 2 (Nat.sub n 1)))) (Nat.shiftRight s.t u)
  ⟨Nat.lor s.r (Nat.shiftLeft 1 x),b,
    Nat.lor s.v (Nat.shiftLeft 1 (Nat.mul 2 (Nat.sub (Nat.sub n 1) x))),
    Nat.lor s.t (Nat.shiftLeft 1 v),p⟩

def bl (s : S) (x : Nat) (p : Bool) : S :=
  { s with b := Nat.lor s.b (Nat.shiftLeft 1 (Nat.mul 2 x)), sym := p }

def ap (k a d : Nat) : Nat :=
  Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul k d)) 1)
    (Nat.sub (Nat.shiftLeft 1 d) 1)) a

def step (n k w : Nat) (s : S) (l : List S) : List S :=
  let a := Nat.land w 255
  let d := Nat.land (Nat.shiftRight w 8) 15
  let t := Nat.shiftRight w 12
  let x := Nat.add a (Nat.mul (Nat.sub t 1) d)
  let m := ap k (Nat.mul 2 a) (Nat.mul 2 d)
  let fail := s :: l
  bif Nat.ble 1 d then
    bif Nat.ble (Nat.add (Nat.add a (Nat.mul (Nat.sub k 1) d)) 1) n then
      bif Nat.beq t 0 then
        bif Nat.beq (Nat.land s.b m) m then l else fail
      else
        let z := Nat.shiftLeft 1 x
        bif Nat.ble (Nat.add x 1) n && Nat.beq (Nat.land s.r z) 0 &&
            Nat.beq (Nat.land (Nat.lor s.b (Nat.shiftLeft 1 (Nat.mul 2 x))) m) m then
          add n s x s.sym :: l
        else fail
    else fail
  else
    bif Nat.beq t 2 then
      bif Nat.ble (Nat.add a 1) n && Nat.beq (Nat.land s.r (Nat.shiftLeft 1 a)) (Nat.shiftLeft 1 a) &&
        Nat.beq (Nat.land s.b (Nat.shiftLeft 1 (Nat.mul 2 a))) (Nat.shiftLeft 1 (Nat.mul 2 a)) then l else fail
    else
      let u := a
      let y := Nat.sub (Nat.sub n 1) u
      bif Nat.ble (Nat.add u 1) n && Nat.beq (Nat.land s.r (Nat.shiftLeft 1 u)) 0 then
        bif Nat.beq t 3 then
          let p := s.sym && Nat.beq u y
          add n s u p :: bl s u p :: l
        else
          bif s.sym && !(Nat.beq u y) && Nat.beq (Nat.land s.r (Nat.shiftLeft 1 y)) 0 then
            add n (add n s u true) y true :: bl (bl s u true) y true ::
              bl (add n s u false) y false :: l
          else fail
      else fail

def tick (n k w : Nat) (st : List S) : List S :=
  List.casesOn st [] (fun s l => step n k (Nat.land w 65535) s l)

def burst (n k w : Nat) (st : List S) : List S :=
  tick n k (Nat.shiftRight w 48) (tick n k (Nat.shiftRight w 32)
    (tick n k (Nat.shiftRight w 16) (tick n k w st)))

noncomputable def chunk (n k : Nat) : Nat → Nat → List S → List S :=
  Nat.rec (motive := fun _ => Nat → List S → List S) (fun _ s => s)
    (fun _ r w st => List.casesOn st []
      (fun s l => r (Nat.shiftRight w 64) (burst n k w (s :: l))))

noncomputable def seg (n k : Nat) : List Nat → List S → List S :=
  List.rec (motive := fun _ => List S → List S) (fun s => s)
    (fun w _ r st => r (chunk n k (Nat.add (Nat.land w 31) 1) (Nat.shiftRight w 5) st))

namespace Bits
open WellFounded.Nat

private theorem fx {α : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → h y < h x → Nat) → Nat) (x : α)
    (e : ∀ x f g, (∀ y p, f y p = g y p) → F x f = F x g) :
    fix (motive := fun _ => Nat) h F x =
      F x (fun y _ => fix (motive := fun _ => Nat) h F y) := by
  let go := fix.go (motive := fun _ => Nat) h F
  have aux (a b : Nat) (y : α) (p : h y < a) (q : h y < b) : go a y p = go b y q := by
    induction a generalizing b y with
    | zero => cases p
    | succ a ih =>
      cases b with
      | zero => cases q
      | succ b => apply e; intro z r; apply ih
  unfold fix
  refine (aux _ (h x + 1) x _ (Nat.lt_succ_self _)).trans ?_
  apply e
  intro z r
  apply aux

private theorem bw (f : Bool → Bool → Bool) (x y : Nat) :
    Nat.bitwise f x y =
    if x = 0 then if f false true then y else 0
    else if y = 0 then if f true false then x else 0
    else let r := Nat.bitwise f (x/2) (y/2)
         if f (decide (x%2=1)) (decide (y%2=1)) then r+r+1 else r+r := by
  delta Nat.bitwise Nat.bitwise._unary
  rw [fx]
  · rfl
  · rintro ⟨n,m⟩ g k e
    dsimp only
    split
    · rfl
    split
    · rfl
    rw [e]

theorem sr {i j : Nat} (x : Nat) :
    (x >>> i).testBit j = x.testBit (i+j) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_add]

theorem ts (x i : Nat) : x.testBit (i+1) = (x/2).testBit i := by
  unfold Nat.testBit
  rw [Nat.shiftRight_succ_inside]

theorem z (i : Nat) : Nat.testBit 0 i = false := by
  rw [Nat.testBit, Nat.zero_shiftRight]
  rfl

theorem t0 (x : Nat) : x.testBit 0 = decide (x%2=1) := by
  change (Nat.bitwise and 1 x != 0) = _
  rw [bw]
  cases x with
  | zero => rfl
  | succ n =>
    rw [bw]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases Nat.mod_two_eq_zero_or_one (n+1) with
    | _ p => rw [p]; rfl

theorem sl {i j : Nat} (x : Nat) :
    (x <<< i).testBit j = (decide (j ≥ i) && x.testBit (j-i)) := by
  induction i generalizing j with
  | zero => simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero]; rfl
  | succ i h =>
    rw [Nat.shiftLeft_succ, Nat.mul_comm 2]
    cases j with
    | zero => rw [t0, Nat.mul_mod_left]; rfl
    | succ j =>
      rw [ts, Nat.mul_div_cancel _ (by decide : 0 < 2), h, Nat.succ_sub_succ_eq_sub]
      simp only [ge_iff_le, Nat.succ_le_succ_iff]

theorem one {n m : Nat} : (1 <<< n : Nat).testBit m = decide (n=m) := by
  rw [Nat.one_shiftLeft]
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => rw [ts]; exact z m
  | succ n h =>
    rw [Nat.pow_succ]
    cases m with
    | zero => rw [t0, Nat.mul_mod_left]; rfl
    | succ m => rw [ts, Nat.mul_div_cancel _ (by decide : 0 < 2), h]; simp only [Nat.succ.injEq]

private theorem spec (f : Bool → Bool → Bool) (h : f false false = false) (x y i : Nat) :
    (Nat.bitwise f x y).testBit i = f (x.testBit i) (y.testBit i) := by
  induction i generalizing x y with
  | _ =>
    rw [bw]
    by_cases hx : x = 0
    · subst x
      cases p : f false true <;> simp only [z, ↓reduceIte, Bool.false_eq_true]
      all_goals
        generalize Nat.testBit y _ = b
        cases b <;> simp only [p,h]
    by_cases hy : y = 0
    · subst y
      cases p : f true false <;> simp only [hx,z,↓reduceIte,Bool.false_eq_true]
      all_goals
        generalize Nat.testBit x _ = b
        cases b <;> simp only [p,h]
    simp only [hx,hy,↓reduceIte,← Nat.two_mul]
    cases p : f (decide (x%2=1)) (decide (y%2=1)) <;>
      simp only [↓reduceIte, Bool.false_eq_true]
    all_goals
      first
      | rw [t0,t0,t0,p]; first | rw [Nat.mul_mod_right]; rfl | rw [Nat.mul_add_mod]; rfl
      | rename_i n ih
        rw [ts,ts,ts]
        first
        | rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), ih]
        | rw [Nat.add_comm _ 1, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
            show 1 / 2 = 0 by rfl, Nat.zero_add, ih]

theorem bo (x y i : Nat) : (x ||| y).testBit i = (x.testBit i || y.testBit i) :=
  spec or rfl x y i
theorem ba (x y i : Nat) : (x &&& y).testBit i = (x.testBit i && y.testBit i) :=
  spec and rfl x y i

theorem bx (x y i : Nat) : (x ^^^ y).testBit i = (x.testBit i != y.testBit i) :=
  spec bne rfl x y i

theorem zero {x : Nat} (h : ∀ i, x.testBit i = false) : x = 0 := by
  suffices ∀ k a : Nat, a ≤ k → (∀ i, a.testBit i = false) → a = 0 from
    this x x (Nat.le_refl _) h
  intro k
  induction k with
  | zero => exact fun _ u _ => Nat.eq_zero_of_le_zero u
  | succ k ih =>
    intro a u e
    have small : a/2 ≤ k := by
      cases a with
      | zero => exact Nat.zero_le _
      | succ d => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.div_lt_self (Nat.succ_pos _) (by decide : 1 < 2)) u)
    have half := ih (a/2) small (fun i => by rw [← ts,e])
    have m : a%2 = 0 := (Nat.mod_two_eq_zero_or_one a).resolve_right (fun p => by
      have q := e 0
      rw [t0,p] at q
      contradiction)
    exact (Nat.mod_add_div a 2).symm.trans (by rw [m,half])

private def geom (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ d * geom d k + 1

private theorem prod (d k : Nat) :
    geom d k * (2 ^ d - 1) + 1 = 2 ^ (k*d) := by
  induction k with
  | zero => rw [geom,Nat.zero_mul,Nat.zero_mul,Nat.pow_zero]
  | succ k ih =>
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.sub_add_cancel (Nat.two_pow_pos d), ← Nat.mul_succ,
      Nat.succ_eq_add_one, ih, Nat.succ_mul, Nat.add_comm (k*d), Nat.pow_add]

private theorem geomBit (d k j : Nat) (hj : j < k) :
    (geom (d+1) k).testBit (j*(d+1)) = true := by
  induction k generalizing j with
  | zero => cases hj
  | succ k ih =>
    rw [geom, Nat.pow_succ', Nat.mul_assoc]
    cases j with
    | zero => rw [Nat.zero_mul,t0,Nat.mul_add_mod]; rfl
    | succ j =>
      rw [Nat.succ_mul j, ← Nat.add_assoc, ts, Nat.add_comm _ 1,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2), show 1 / 2 = 0 by rfl, Nat.zero_add,
        Nat.mul_comm (2^d), ← Nat.shiftLeft_eq, sl, Nat.add_sub_cancel,
        decide_eq_true (Nat.le_add_left _ _), Bool.true_and, ih _ (Nat.lt_of_succ_lt_succ hj)]

theorem apBit {d k a j : Nat} (hd : 0 < d) (hj : j < k) :
    (ap k a d).testBit (a + j*d) := by
  change ((((1 <<< (k*d)) - 1) / ((1 <<< d) - 1)) <<< a : Nat).testBit (a + j*d) = true
  have h := congrArg (fun x : Nat => x - 1) (prod d k)
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← h,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hd))),
    sl, Nat.add_sub_cancel_left, decide_eq_true (Nat.le_add_right _ _), Bool.true_and]
  cases d with
  | zero => cases hd
  | succ d => exact geomBit d k j hj
end Bits
open Bits

abbrev Color := Nat → Bool
def Valid (n k : Nat) (f : Color) : Prop :=
  (∀ a d : Nat, 0 < d → a + 2*d < n → ¬(f a ∧ f (a+d) ∧ f (a+2*d))) ∧
  (∀ a d : Nat, 0 < d → a + (k-1)*d < n → ¬∀ j < k, ¬f (a+j*d))

def flip (n : Nat) (f : Color) (x : Nat) := f (n-1-x)
variable {x y i j n k a d : Nat} {s : S} {p : Bool} {f : Color} {l : List S}

theorem rev (hx : x < n) : n-1-x < n ∧ n-1-(n-1-x) = x :=
  ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hx) (by decide)),
    Nat.sub_sub_self (Nat.le_sub_one_of_lt hx)⟩

theorem frame {t : Nat} (h : a+t < n) :
    let b := n-1-(a+t)
    b+t < n ∧ ∀ u v : Nat, v+u = t → n-1-(a+u) = b+v := by
  let b := n-1-(a+t)
  have e : b+(a+t) = n-1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt h)
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left t a) b)
      (e.symm ▸ Nat.sub_lt (Nat.zero_lt_of_lt h) (by decide : 0 < 1) : b+(a+t) < n)
  · intro u v he
    apply Nat.sub_eq_of_eq_add
    rw [Nat.add_assoc b v, Nat.add_left_comm v a, he, e]

theorem reflect (hk : 1 ≤ k) (v : Valid n k f) : Valid n k (flip n f) := by
  unfold Valid flip
  constructor
  · rintro a d hd hb ⟨h0,h1,h2⟩
    obtain ⟨bound,eq⟩ := frame hb
    apply v.1 _ d hd bound
    have z' := eq 0 (2*d) (Nat.add_zero _)
    rw [Nat.add_zero a] at z'
    rw [z'] at h0
    rw [eq d d (Nat.two_mul d).symm] at h1
    rw [eq _ 0 (Nat.zero_add _), Nat.add_zero] at h2
    exact ⟨h2,h1,h0⟩
  · intro a d hd hb h
    obtain ⟨bound,eq⟩ := frame hb
    apply v.2 _ d hd bound
    intro j hj
    have e : j*d+(k-1-j)*d = (k-1)*d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hj)]
    rw [← eq _ _ e]
    exact h _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk (Nat.zero_lt_succ 0)))

theorem noMid {b c : Nat} (hv : Valid n k f)
    (ha : a < n) (hb : b < n) (he : a+b = 2*c) (hne : a ≠ b)
    (ra : f a) (rb : f b) (rc : f c) : False := by
  have bad {x y : Nat} (h : x < y) (hy : y < n) (e : x+y = 2*c)
      (rx : f x) (ry : f y) : False := by
    have lt : x < c := by
      apply Nat.lt_of_not_ge
      intro g
      have q := Nat.mul_le_mul_left 2 g
      rw [← e, Nat.two_mul] at q
      exact Nat.not_le_of_lt (Nat.add_lt_add_left h x) q
    have e1 := Nat.add_sub_of_le (Nat.le_of_lt lt)
    have e2 : x + 2*(c-x) = y := by
      apply Nat.add_left_cancel (n := x)
      rw [← Nat.add_assoc, ← Nat.two_mul, ← Nat.mul_add, e1, e]
    apply hv.1 x (c-x) (Nat.sub_pos_of_lt lt) (by rw [e2]; exact hy)
    rw [e1,e2]
    exact ⟨rx,rc,ry⟩
  exact (Nat.lt_or_gt_of_ne hne).elim (fun h => bad h hb he ra rb)
    (fun h => bad h ha ((Nat.add_comm b a).trans he) rb ra)

theorem far (e : i+j = 2*x) (h : j ≠ x) : i ≠ j := by
  rintro rfl
  exact h (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [Nat.two_mul i,e]))

theorem revAP (hj : j < n) (hl : 2*x ≤ n-1+i)
    (e : n-1+i-2*x = n-1-j) : i+j = 2*x := by
  apply Nat.add_left_cancel (n := n-1)
  calc
    _ = (n-1-j+2*x)+j := by rw [← e,Nat.sub_add_cancel hl,Nat.add_assoc]
    _ = (n-1-j+j)+2*x := by ac_rfl
    _ = _ := by rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

def Tab (r m : Nat) (g : Nat → Nat) (P : Nat → Prop) :=
  ∀ i, m.testBit i → ∃ j, r.testBit j ∧ P j ∧ i = g j

structure World (n k : Nat) (s : S) (f : Color) : Prop where
  val : Valid n k f
  r : ∀ i, s.r.testBit i → i < n ∧ f i
  b : ∀ i < n, s.b.testBit (2*i) → ¬f i
  v : Tab s.r s.v (fun j => 2*(n-1-j)) (fun _ => True)
  t : Tab s.r s.t (fun j => 4*j) (fun _ => True)

theorem ins {m : Nat} :
    (m ||| (1 <<< x)).testBit i = true ↔ m.testBit i ∨ i = x := by
  rw [bo,one,Bool.or_eq_true,decide_eq_true_eq,eq_comm (a := x)]

theorem tab {r m : Nat} {g : Nat → Nat} {P : Nat → Prop} [Decidable (P x)]
    (h : Tab r m g P) :
    Tab (r ||| (1 <<< x)) (if P x then m ||| (1 <<< g x) else m) g P := by
  intro i hi
  have old (q : m.testBit i) : ∃ j, (r ||| (1 <<< x)).testBit j ∧ P j ∧ i = g j := by
    obtain ⟨j,t,u,v⟩ := h i q
    exact ⟨j,ins.mpr (.inl t),u,v⟩
  split at hi
  · rename_i hp
    exact (ins.mp hi).elim old (fun q => ⟨x,ins.mpr (.inr rfl),hp,q⟩)
  · exact old hi

theorem half {u v : Nat} (h : 2*u=2*v) : u=v :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem red (w : World n k s f) (hx : x < n) (fr : ¬s.r.testBit x) (rx : f x) :
    World n k (add n s x p) f := by
  refine ⟨w.val,?_,?_,tab (x := x) w.v,tab (x := x) w.t⟩
  · intro i h
    exact (ins.mp h).elim (w.r i) (fun q => q.symm ▸ (show x < n ∧ f x from ⟨hx,rx⟩))
  · intro i hi h ri
    change (s.b ||| (s.r <<< x) ||| ((s.v <<< (4*x)) >>> (2*(n-1))) |||
      (s.t >>> (2*x))).testBit (2*i) = true at h
    simp only [bo,Bool.or_eq_true,sr,sl,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with (((h|⟨hl,h⟩)|⟨hl,h⟩)|h)
    · exact w.b i hi h ri
    · obtain ⟨hj,rj⟩ := w.r _ h
      exact noMid w.val hx hj (Nat.add_sub_of_le hl) (fun q => fr (q.symm ▸ h)) rx rj ri
    · obtain ⟨j,t,_,e⟩ := w.v _ h
      obtain ⟨hj,rj⟩ := w.r _ t
      have eq4 : 4*x=2*(2*x) := (Nat.mul_assoc 2 2 x)
      rw [eq4,← Nat.mul_add] at hl e
      rw [← Nat.mul_sub] at e
      have u := revAP hj (Nat.le_of_mul_le_mul_left hl (by decide : 0 < 2)) (half e)
      exact noMid w.val hi hj u (far u (fun q => fr (q ▸ t))) ri rj rx
    · obtain ⟨j,t,_,e⟩ := w.t _ h
      have eq4 : 4*j=2*(2*j) := (Nat.mul_assoc 2 2 j)
      change 2*x+2*i=4*j at e
      rw [eq4,← Nat.mul_add,Nat.add_comm x i] at e
      have u := half e
      exact noMid w.val hi hx u (far u (fun q => fr (q.symm ▸ t))) ri rx (w.r _ t).2

theorem blue (w : World n k s f) (bx : ¬f x) : World n k (bl s x p) f := by
  refine ⟨w.val,w.r,?_,w.v,w.t⟩
  intro i hi h
  exact (ins.mp h).elim (w.b i hi) (fun q => (half q).symm ▸ bx)

def Sat (n k : Nat) (s : S) :=
  ∃ f, World n k s f ∧ (s.sym → World n k s (flip n f))

def Live (n k : Nat) : List S → Prop
  | [] => False
  | s::l => Sat n k s ∨ Live n k l

theorem splitOne (h : Sat n k s) (hx : x < n) (fr : ¬s.r.testBit x)
    (hp : p → s.sym ∧ x = n-1-x) :
    Sat n k (add n s x p) ∨ Sat n k (bl s x p) := by
  obtain ⟨g,w,t⟩ := h
  have e (u : p) : flip n g x = g x := congrArg g (hp u).2.symm
  by_cases r : g x
  · exact .inl ⟨g,red w hx fr r,fun u => red (t (hp u).1) hx fr ((e u).symm ▸ r)⟩
  · exact .inr ⟨g,blue w r,fun u => blue (t (hp u).1) (fun v => r ((e u) ▸ v))⟩

theorem mirror (h : Sat n k s) (hx : x < n) (fr : ¬s.r.testBit x)
    (hs : s.sym) (ey : y = n-1-x) (ne : x ≠ y) (fy : ¬s.r.testBit y) :
    Sat n k (add n (add n s x true) y true) ∨
    Sat n k (bl (bl s x true) y true) ∨ Sat n k (bl (add n s x false) y false) := by
  obtain ⟨g,w,t⟩ := h
  have v := t hs
  have hy : y < n := ey.symm ▸ (rev hx).1
  have ex : flip n g x = g y := congrArg g ey.symm
  have ee : flip n g y = g x := congrArg g (by rw [ey,(rev hx).2])
  have fresh : ¬(add n s x true).r.testBit y :=
    fun z' => (ins.mp z').elim fy (Ne.symm ne)
  by_cases a : g x <;> by_cases b : g y
  · exact .inl ⟨g,red (red w hx fr a) hy fresh b,
      fun _ => red (red v hx fr (ex.symm ▸ b)) hy fresh (ee.symm ▸ a)⟩
  · exact .inr (.inr ⟨g,blue (red w hx fr a) b,fun q => nomatch q⟩)
  · exact .inr (.inr ⟨_,blue (red v hx fr (ex.symm ▸ b)) (fun q => a (ee ▸ q)),
      fun q => nomatch q⟩)
  · exact .inr (.inl ⟨g,blue (blue w a) b,
      fun _ => blue (blue v (fun q => b (ex ▸ q))) (fun q => a (ee ▸ q))⟩)

theorem fresh (h : Nat.land s.r (Nat.shiftLeft 1 x) = 0) : ¬s.r.testBit x := by
  intro r
  change s.r &&& (1 <<< x) = 0 at h
  have q := congrArg (fun m : Nat => m.testBit x) h
  rw [ba,one,r,z] at q
  simp only [decide_true,Bool.true_and] at q
  contradiction

theorem impossible (w : World n k s f) (hd : 0 < d) (hb : a+(k-1)*d < n)
    {m : Nat} (he : Nat.land m (ap k (2*a) (2*d)) = ap k (2*a) (2*d))
    (h : ∀ i < n, m.testBit (2*i) → ¬f i) : False := by
  apply w.val.2 a d hd hb
  intro j hj
  have z' : (m &&& ap k (2*a) (2*d)).testBit (2*(a+j*d)) = true := by
    change (Nat.land m _).testBit _ = true
    rw [he]
    rw [Nat.mul_add, Nat.mul_left_comm 2 j]
    exact apBit (Nat.mul_pos (by decide : 0 < 2) hd) hj
  rw [ba,Bool.and_eq_true] at z'
  exact h _ (Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt hj)) a) hb) z'.1

theorem bit {r : Nat} (h : Nat.land r (Nat.shiftLeft 1 i) = Nat.shiftLeft 1 i) : r.testBit i := by
  change r &&& (1 <<< i) = 1 <<< i at h
  have u := congrArg (fun a : Nat => a.testBit i) h
  simp only [ba,one,decide_true,Bool.and_true] at u
  exact u

theorem stepSound {w : Nat} : Live n k (s::l) → Live n k (step n k w s l) := by
  intro h
  simp only [step,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,
    Bool.not_eq_true',← Bool.not_eq_true]
  split
  · rename_i hd
    split
    · rename_i hb
      split
      · split
        · rename_i he
          rcases h with ⟨_,v,_⟩|q
          · exact (impossible v hd hb he v.b).elim
          · exact q
        · exact h
      · split
        · rename_i e
          rcases h with ⟨g,v,t⟩|q
          · have get {f : Color} (u : World n k s f) :
                World n k (add n s (Nat.add (Nat.land w 255) (Nat.mul (Nat.sub (Nat.shiftRight w 12) 1) (Nat.land (Nat.shiftRight w 8) 15))) s.sym) f := by
              apply red u e.1.1 (fresh e.1.2)
              apply Decidable.byContradiction
              intro nb
              apply impossible u hd hb e.2
              intro i hi b
              exact (ins.mp b).elim (u.b i hi) (fun q =>
                (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) q).symm ▸ nb)
            exact .inl ⟨g,get v,fun a => get (t a)⟩
          · exact .inr q
        · exact h
    · exact h
  · split
    · split
      · rename_i e
        rcases h with ⟨_,v,_⟩|q
        · exact (v.b _ e.1.1 (bit e.2) ((v.r _ (bit e.1.2)).2)).elim
        · exact q
      · exact h
    · split
      · rename_i e
        split
        · rcases h with g|q
          · rcases splitOne (p := s.sym && Nat.beq (Nat.land w 255)
                (Nat.sub (Nat.sub n 1) (Nat.land w 255))) g e.1 (fresh e.2)
                (by simp only [Bool.and_eq_true,Nat.beq_eq]; exact id) with u|v
            · exact .inl u
            · exact .inr (.inl v)
          · exact .inr (.inr q)
        · split
          · rename_i t
            rcases h with g|q
            · rcases mirror g e.1 (fresh e.2) t.1.1 rfl t.1.2 (fresh t.2) with u|v|z'
              · exact .inl u
              · exact .inr (.inl v)
              · exact .inr (.inr (.inl z'))
            · exact .inr (.inr (.inr q))
          · exact h
      · exact h

theorem tickSound {w : Nat} : Live n k l → Live n k (tick n k w l) := by
  cases l with
  | nil => exact id
  | cons s l => exact stepSound (w := Nat.land w 65535)

theorem burstSound {w : Nat} : Live n k l → Live n k (burst n k w l) :=
  fun h => tickSound (w := Nat.shiftRight w 48) (tickSound (w := Nat.shiftRight w 32)
    (tickSound (w := Nat.shiftRight w 16) (tickSound (w := w) h)))

theorem chunkSound {i w : Nat} : Live n k l → Live n k (chunk n k i w l) := by
  induction i generalizing l w with
  | zero => exact id
  | succ i ih =>
    cases l with
    | nil => exact fun h => False.elim h
    | cons s l => exact fun h => ih (w := Nat.shiftRight w 64) (burstSound (w := w) h)

theorem segSound {code : List Nat} : Live n k l → Live n k (seg n k code l) := by
  induction code generalizing l with
  | nil => exact id
  | cons w ws ih =>
    intro h
    exact ih (chunkSound (i := Nat.add (Nat.land w 31) 1) (w := Nat.shiftRight w 5) h)

def start : List S := [⟨0,0,0,0,true⟩]
def Reach (n k : Nat) (l : List S) := ∀ f, Valid n k f → Live n k l

theorem root (hk : 1 ≤ k) : Reach n k start := by
  have init {g : Color} (v : Valid n k g) :
      World n k ⟨0,0,0,0,true⟩ g := by
    constructor
    · exact v
    · intro i h; rw [z] at h; contradiction
    · intro i _ h; rw [z] at h; contradiction
    all_goals intro i h; rw [z] at h; contradiction
  intro g v
  exact .inl ⟨g,init v,fun _ => init (reflect hk v)⟩

theorem join {code : List Nat} {t : List S}
    (p : Reach n k l) (h : seg n k code l = t) : Reach n k t :=
  fun g v => h ▸ segSound (code := code) (p g v)

theorem finish (p : Reach n k []) : ∀ g, ¬Valid n k g := fun g v => p g v

theorem sound {code : List Nat} (hk : 1 ≤ k) (h : seg n k code start = []) :
    ∀ g, ¬Valid n k g := finish (join (root hk) h)
end NegRupV4

namespace NegRupV4
open Bits

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j+1 => starts m d j &&& (m >>> ((j+1)*d))
def clear (m j : Nat) : Nat → Bool
  | 0 => true
  | d+1 => (starts m (d+1) j == 0) && clear m j d
variable {m j d n k a : Nat}

theorem zeros (h : clear m j n) (hd : 0 < d) (le : d ≤ n) : starts m d j = 0 := by
  induction n with
  | zero => exact (Nat.not_le_of_lt hd le).elim
  | succ n ih =>
    rw [clear,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le le with p|p
    · exact ih h.2 (Nat.le_of_lt_succ p)
    · exact p.symm ▸ Nat.eq_of_beq_eq_true h.1

theorem runs (h : ∀ i ≤ j, m.testBit (a+i*d)) : (starts m d j).testBit a := by
  induction j with
  | zero =>
    have u := h 0 (Nat.le_refl _)
    rw [Nat.zero_mul,Nat.add_zero] at u
    exact u
  | succ j ih =>
    rw [starts,ba,sr,Nat.add_comm,ih (fun i hi => h i (Nat.le_succ_of_le hi)),h _ (Nat.le_refl _)]
    rfl

theorem stop (hj : 0 < j) (h : clear m j ((n-1)/j)) (hd : 0 < d) (hb : a+j*d < n) :
    ¬∀ i ≤ j, m.testBit (a+i*d) := by
  intro q
  have u : d ≤ (n-1)/j := (Nat.le_div_iff_mul_le hj).mpr
    (by rw [Nat.mul_comm]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_sub_one_of_lt hb))
  have r := runs q
  rw [zeros h hd u,z] at r
  contradiction

theorem ones {i : Nat} (hi : i < n) : (2^n-1).testBit i = true := by
  have e (t : Nat) : 2^(t+1)-1 = 1+2*(2^t-1) := by
    rw [Nat.pow_succ,Nat.mul_comm,Nat.mul_sub,Nat.mul_one,Nat.add_comm]
    exact congrArg (fun x : Nat => x-1)
      (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 (Nat.two_pow_pos t) : 2 ≤ 2*2^t)).symm
  induction n generalizing i with
  | zero => cases hi
  | succ n ih =>
    rw [e]
    cases i with
    | zero => rw [t0,Nat.add_mul_mod_self_left]; rfl
    | succ i =>
      rw [ts,Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt (by decide : 1 < 2),Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem lower (hk : 1 < k) (hr : clear m 2 ((n-1)/2))
    (hb : clear ((2^n-1) ^^^ m) (k-1) ((n-1)/(k-1))) : Valid n k m.testBit := by
  constructor
  · rintro a d hd b ⟨x,y,z'⟩
    apply stop (by decide) hr hd b
    intro i hi
    match i with
    | 0 => rw [Nat.zero_mul,Nat.add_zero]; exact x
    | 1 => rw [Nat.one_mul]; exact y
    | 2 => exact z'
    | _+3 => exact (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left _ _)) hi)).elim
  · intro a d hd b t
    apply stop (Nat.sub_pos_of_lt hk) hb hd b
    intro i hi
    have r := t i (Nat.lt_of_le_of_lt hi (Nat.sub_lt (Nat.lt_trans (by decide) hk) (by decide)))
    have h := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a) b
    rw [bx,ones h,Bool.eq_false_iff.mpr r]
    rfl

def Exact (n k : Nat) := (∀ f, ¬Valid n k f) ∧ (∃ f, Valid (n-1) k f)
end NegRupV4
