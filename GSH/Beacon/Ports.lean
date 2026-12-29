module

public import GSH.Beacon.Detect

@[expose] public section

/-!
The two exact address systems. The coarse Y address is chosen
later using the same names as the exact one. Neither uses the
new angular labels.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {T : Tables p} {n : Nat} {P : Int}

abbrev Port (T : Tables p) (n : Nat) := Channel T.Answers p.B n

structure Ports (T : Tables p) (n : Nat) where
  W : Port T n
  E : Port T n
  one : Coprime T.total W.order
  two : Coprime (T.total*W.order) E.order

namespace Ports
variable (D : Ports T n)

def plain := T.total*D.W.order*D.E.X.order
def micro := D.E.Y.order
def order := D.plain*D.micro

theorem plainPos : 0<D.plain := Int.mul_pos (Int.mul_pos T.pos D.W.pos) D.E.X.big
theorem microPos : 0<D.micro := D.E.Y.big
theorem pos : 0<D.order := Int.mul_pos D.plainPos D.microPos

theorem separate : Coprime D.plain D.micro :=
  ((D.two.part (Int.dvd_mul_left _ _)).symm.product D.E.cop.symm).symm

theorem make (T : Tables p) (n : Nat) (hp : 0<P) (before : Coprime P T.total) :
    ∃ D : Ports T n, Coprime P D.order := by
  have ex := Channel.generate T.listed p.B n
  obtain ⟨w⟩ := ex _ (Int.mul_pos hp T.pos)
  obtain ⟨e⟩ := ex _ (Int.mul_pos hp (Int.mul_pos T.pos w.pos))
  let D : Ports T n := ⟨w.code,e.code,(w.cop.symm.part (Int.dvd_mul_left _ _)).symm,
    (e.cop.symm.part (Int.dvd_mul_left _ _)).symm⟩
  refine ⟨D,?_⟩
  have ok := (before.product (w.cop.symm.part (Int.dvd_mul_right _ _)).symm).product
    (e.cop.symm.part (Int.dvd_mul_right _ _)).symm
  unfold order plain micro
  rw [Int.mul_assoc]
  exact ok

/-- The two omitted conditions use the forward marker and its
coarse address and so cannot be merged into this fixed residue. -/
theorem fixed (t a b : Int) (F G : T.Answers) (s : Fin n) (j : D.W.Mark) :
    ∃ e, ∀ d, d%D.plain=e%D.plain →
      d%T.total=t%T.total ∧ D.W.hitX (d-a) F s ∧ D.W.hitY (d-a) j ∧
      D.E.hitX (b-d) G s := by
  obtain ⟨u,ux,uy⟩ := D.W.cop.crt (D.W.X.addr (F,s)+a) (D.W.Y.addr j+a)
  obtain ⟨v,f,g⟩ := D.one.crt t u
  obtain ⟨w,y,z⟩ := (D.two.part (Int.dvd_mul_right _ _)).crt v (b-D.E.X.addr (G,s))
  refine ⟨w,?_⟩
  intro d hd
  have mid := (down hd (Int.dvd_mul_right _ _)).trans y
  have h := (down mid (Int.dvd_mul_left _ _)).trans g
  have e := (down hd (Int.dvd_mul_left _ _)).trans z
  refine ⟨(down mid (Int.dvd_mul_right _ _)).trans f,?_,?_,?_⟩
  · apply Carry.Close.of_eq_mod
    simpa only [Int.add_sub_cancel] using congr_sub (u:=a)
      ((down h (Int.dvd_mul_right _ _)).trans ux) rfl
  · apply Carry.Close.of_eq_mod
    simpa only [Int.add_sub_cancel] using congr_sub (u:=a)
      ((down h (Int.dvd_mul_left _ _)).trans uy) rfl
  · apply Carry.Close.of_eq_mod
    simpa only [show b-(b-D.E.X.addr (G,s))=D.E.X.addr (G,s) by omega] using congr_sub (x:=b) rfl e

end Ports

end
end GSH.Beacon
