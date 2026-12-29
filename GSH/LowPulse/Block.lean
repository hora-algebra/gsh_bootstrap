module

public import GSH.LowPulse.Vote

@[expose] public section

/-!
Ordinary blocks used on both sides of the unique truncated
place. Decoding is defined on all integers. The order of
coordinates is fixed as soon as the part is supplied.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Pack
variable {I : Type}

structure Block (I : Type) extends Base I where
  seq : List I
  nd : seq.Nodup
  all : ∀ i, i∈seq

noncomputable section
open Classical
namespace Block
variable (b : Block I) {δ n m : Int} {x y z : Vec I}

def size := order b.toBase b.seq
def enc (x : Vec I) := value b.toBase x b.seq
def dec (n : Int) := unpack b.toBase b.seq n
def ok (x : Vec I) := ∀ i, Digit (b.B i) (x i)
def range (x : Vec I) := ∀ i, Signed (b.B i) (x i)
def close (δ : Int) (x y z : Vec I) := ∀ i, Close (b.B i) δ (x i+y i) (z i)

theorem sp : 0<b.size := order_pos b.toBase b.seq
theorem valid (h : b.ok x) : Digit b.size (b.enc x) := Pack.valid _ h _
theorem signed (h : b.range x) : Signed b.size (b.enc x) := Pack.signed _ h _
theorem reading (n : Int) : b.ok (b.dec n) := unpack_valid _ _ _
theorem calculate (h : Digit b.size n) : b.enc (b.dec n)=n := unpack_value _ b.nd h
theorem read (h : b.ok x) : b.dec (b.enc x)=x :=
  funext fun i => unpack_unique _ _ h rfl (b.all i)
theorem exact (h : b.ok x) (e : b.enc x%b.size=n%b.size) : b.dec n=x :=
  funext fun i => unpack_unique _ _ h e (b.all i)
theorem nearby (a : 2≤δ) (u : b.range x) (v : b.range y)
    (c : Close b.size δ (b.enc x+b.enc y) n) :
    b.close δ x y (b.dec n) :=
  fun i => Pack.nearby _ a u v c (b.all i)

theorem add (x y : Vec I) : b.enc (valSum x y)=b.enc x+b.enc y := Pack.add _ x y _

def side (top : Bool) : Vec I := fun i => if top then b.B i-1 else 0

theorem side_ok (top : Bool) : b.ok (b.side top) := by
  intro i;have := b.pos i
  unfold Digit side
  split <;> omega

theorem endpoints (t : Bool) :
    b.enc (b.side t)=(if t then b.size-1 else 0) := by
  suffices e : ∀ l : List I, value b.toBase (b.side t) l=
      (if t then order b.toBase l-1 else 0) from e b.seq
  intro l
  induction l with
  | nil => simp [value,order]
  | cons i l ih =>
    rw [value,ih,order,side]
    cases t <;> simp [Int.mul_sub] <;> omega

theorem edge (h : b.ok x) (t : Bool) :
    b.enc x=(if t then b.size-1 else 0) ↔ x=b.side t := by
  rw [←b.endpoints]
  constructor
  · intro e
    exact (b.read h).symm.trans ((congrArg b.dec e).trans (b.read (b.side_ok t)))
  · intro e;rw [e]

def stage (p : Stages.Part) : Block p.I := ⟨p.base,p.seq,p.nd,p.all⟩

def uniform (b : Int) (p : 0<b) (h : Listed I) : Block I :=
  let s := Count.thin h.choose
  ⟨⟨fun _ => b,fun _ => p⟩,s.choose,s.choose_spec.1,
    fun j => (s.choose_spec.2.2 j).mpr (h.choose_spec j)⟩

end Block
end
end GSH.LowPulse

