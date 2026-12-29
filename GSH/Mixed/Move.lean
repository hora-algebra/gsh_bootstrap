module

public import GSH.Mixed.Preimage

@[expose] public section

/-!
Deterministic transitions at ordinary and terminal ports.
All numerical corrections are combined on the ordered symbol
by which the prefix becomes long enough.  A new assigned
control is installed only after such a step.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Inquiry.Reader
open Avoider Geom
noncomputable section

variable {α M V D I : Type} {d : Nat}
variable {q : Inquiry (Symbol α M D d) I V}
variable (c : q.Reader)
abbrev Display := c.C.Prefix × V

variable (T : Action α M V)

/-- Default zero on an inapplicable prefix. -/
def plus (s : c.C.Prefix) := (c.now s).getD T.zero

def move (z : c.Display) (a : Symbol α M D d) : c.Display :=
  let s := c.C.step z.1 a
  (s,T.plus (T.act z.2 (a.value T)) (c.plus T s))

def pass (z : c.Display) (t : Tape α M D d) := t.foldl (c.move T) z

@[simp] theorem pass_nil (z : c.Display) : c.pass T z []=z := rfl
@[simp] theorem pass_cons (z : c.Display) (a : Symbol α M D d) (t : Tape α M D d) :
    c.pass T z (a::t)=c.pass T (c.move T z a) t := rfl
theorem pass_append (z : c.Display) (t u : Tape α M D d) :
    c.pass T z (t++u)=c.pass T (c.pass T z t) u := List.foldl_append

theorem settled (test : q.Tests) {p x : Tape α M D d} {a : Symbol α M D d}
    {r : V} (ok : q.instant (p++[a]) x=some r) (v : V) :
    c.move T (c.C.act p,v) a=(c.C.act (p++[a]),T.plus (T.act v (a.value T)) r) := by
  have eq : c.C.step (c.C.act p) a=c.C.act (p++[a]) := c.C.run_act p [a]
  simp only [move,plus,eq,now_act,test.asked ok,Option.getD_some]

theorem control (z : c.Display) (t : Tape α M D d) :
    (c.pass T z t).1=c.C.run z.1 t := by
  induction t generalizing z with
  | nil => rfl
  | cons a t ih => exact ih _

theorem translate (s : c.C.Prefix) (t : Tape α M D d) (x y : V) :
    c.pass T (s,T.plus x y) t =
      ((c.pass T (s,y) t).1,T.plus (T.act x (Tape.prod T t)) (c.pass T (s,y) t).2) := by
  induction t generalizing s x y with
  | nil => simp [Tape.prod,T.id]
  | cons a t ih =>
    simp only [pass_cons,move,T.distrib,T.assoc,Tape.prod]
    exact (ih _ _ _).trans (by rw [T.action])

theorem displays (hv : Listed V) : Listed c.Display := c.C.functions.prod hv

theorem cycle (hv : Listed V) : Nonempty (Cycle c.Display) :=
  Cycle.exists_of (c.displays hv)

theorem repeats (b : Word α) (n : Nat) :
    (Tape.plain (power b n) : Tape α M D d)=power (Tape.plain b) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,Tape.plain_append,ih,power]

theorem invariant (Y : Cycle c.Display) (z : c.Display) (p v : Tape α M D d)
    (b : Word α) {n m w : Nat}
    (dn : Y.start≤n) (dm : Y.start≤m) (div : Y.step ∣ w) (r : n%w=m%w) :
    c.pass T z (p++Tape.plain (power b n)++v)=
      c.pass T z (p++Tape.plain (power b m)++v) := by
  rw [repeats,repeats]
  exact Y.block _ _ _ _ _ dn dm div r

end
end GSH.Mixed.Cold.Inquiry.Reader
