module

public import GSH.Beacon.Shift
public import GSH.Mixed.PacketRows

@[expose] public section

/-!
Choice of the ordinary and weak channels before selecting the
high observation scales. The packet moduli are fixed here.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A D : Type} {n : A → Int} {m : D → Int} {B : Nat} {p : Param}

structure Duo {A D : Type} (n : A → Int) (m : D → Int) where
  x : A
  y : D
  cop : Coprime (n x) (m y)

def Duo.order (u : Duo n m) := n u.x*m u.y

theorem together (a : Generate n) (b : Generate m) : Generate (@Duo.order A D n m) := by
  intro s z
  obtain ⟨i⟩ := a s z
  obtain ⟨j⟩ := b _ (Int.mul_pos z i.pos)
  exact ⟨⟨i.code,j.code,(j.cop.symm.part (Int.dvd_mul_left _ _)).symm⟩,
    Int.mul_pos i.pos j.pos,i.cop.product (j.cop.symm.part (Int.dvd_mul_right _ _)).symm⟩

theorem Duo.merge (u : Duo n m) (a b : Int) :
    ∃ t, ∀ d : Int, d%u.order=t%u.order → d%n u.x=a%n u.x ∧ d%m u.y=b%m u.y := by
  obtain ⟨t,f,g⟩ := u.cop.crt a b
  exact ⟨t,fun _ h => ⟨(down h (Int.dvd_mul_right _ _)).trans f,
    (down h (Int.dvd_mul_left _ _)).trans g⟩⟩

def palette (B : Nat) := 10*B*B+10
theorem space (B : Nat) : 2*(B*B)<palette B := by
  unfold palette
  rw [Nat.mul_assoc];omega

abbrev Hue (p : Param) := Shift p.B (palette p.B)

structure Tables (p : Param) where
  E : Hue p
  R : Hue p
  S : Binary (2*p.B)
  U : Hue p
  V : Hue p
  left : E.order=(p.single:Int)
  right : R.order=(p.opposite:Int)
  bin : S.order=(p.binary:Int)
  total : Int
  pos : 0<total
  crt : ∀ x y z u v, ∃ t, ∀ d : Int, d%total=t%total →
    d%E.order=x%E.order ∧ d%R.order=y%R.order ∧ d%S.order=z%S.order ∧
    d%U.order=u%U.order ∧ d%V.order=v%V.order
  weak : U.order ∣ total ∧ V.order ∣ total

theorem tables (B : Nat) (pb : 0<B) (L : Pay.Limits) (hist : Nat) (P : Int) (hp : 0<P) :
    ∃ (p : Param) (T : Tables p), p.L=L ∧ p.hist=hist ∧ p.B=B ∧ Coprime P T.total := by
  have one := Shift.generate B (Nat.lt_of_le_of_lt (Nat.zero_le _) (space B))
  have pair := together one one
  have joined := together (together pair (Binary.generate (2*B))) pair
  obtain ⟨f⟩ := joined P hp
  let W := f.code
  let E := W.x.x.x
  let R := W.x.x.y
  let S := W.x.y
  have e := E.pos
  have r := R.pos
  have s := S.pos
  let p : Param := ⟨L,B,hist,E.order.toNat,R.order.toNat,S.order.toNat,pb,
    by omega,by omega,by omega⟩
  refine ⟨p,⟨E,R,S,W.y.x,W.y.y,?_,?_,?_,_,f.pos,?_,?_⟩,rfl,rfl,rfl,f.cop⟩
  · simp only [p]; omega
  · simp only [p]; omega
  · simp only [p]; omega
  · intro x y z u v
    obtain ⟨xy,a⟩ := W.x.x.merge x y
    obtain ⟨xyz,b⟩ := W.x.merge xy z
    obtain ⟨uv,c⟩ := W.y.merge u v
    obtain ⟨t,h⟩ := W.merge xyz uv
    refine ⟨t,?_⟩
    intro d g
    obtain ⟨l,k⟩ := h d g
    obtain ⟨ab,st⟩ := b d l
    exact ⟨(a d ab).1,(a d ab).2,st,c d k⟩
  · have dvd : W.y.order ∣ W.order := Int.dvd_mul_left _ _
    exact ⟨Int.dvd_trans (Int.dvd_mul_right _ _) dvd,Int.dvd_trans (Int.dvd_mul_left _ _) dvd⟩

def Tables.channel (T : Tables p) : Channels p :=
  ⟨fun j => ⟨T.E.E j,T.E.width j⟩,fun j => ⟨T.R.E j,T.R.width j⟩,T.S.test⟩


end
end GSH.Beacon
