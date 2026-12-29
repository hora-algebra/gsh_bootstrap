module

public import GSH.Beacon.View

@[expose] public section

/-!
Counting erroneous identifications of a comparison answer.
In either orientation, t is the full displacement and d the
part visible to the detector. Their difference is the actual
physical address.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {B n : Nat}
namespace Channel
variable (D : Channel A B n) {v : D.Raw} {d t r x y k : Int} {a b : A} {s : Fin n}

def read (d : Int) (v : D.Raw) (b : A) :=
  ∃ u, v.val u ∧ ∃ i, D.hitX (u-d) b i

theorem found (physical : D.hitX (t-d) a s) (yes : v.sees t) : D.read d v a := by
  refine ⟨_,yes,s,?_⟩
  exact Carry.Close.of_eq_mod
    ((congr_sub (Int.emod_emod _ _) rfl).trans physical.congr)

def falseAt (t u : Int) (s : Fin n) :=
  ∃ a b : A, ∃ i, b≠a ∧ D.X.decode (u-t) (b,i) (some (a,s))

theorem once (t u : Int) : Mix.Small (D.falseAt t u) 1 := by
  apply Mix.Small.unique
  rintro s w ⟨_,_,_,_,h⟩ ⟨_,_,_,_,g⟩
  exact (Prod.mk.inj (Option.some.inj (D.X.decode_unique h g).2)).2

theorem bad (t : Int) (v : D.Raw) :
    Mix.Small (fun s => ∃ a b d, b≠a ∧ D.hitX (t-d) a s ∧ D.read d v b) B := by
  have old := v.property.1.bind (r:=fun u => D.falseAt t u) (fun u _ => D.once t u)
  rw [Nat.mul_one] at old
  apply old.implies
  rintro s ⟨a,b,d,ne,e,u,hu,j,z⟩
  refine ⟨u,hu,a,b,j,ne,?_,?_⟩
  · exact fun eq => ne (Prod.mk.inj (Option.some.inj eq)).1
  · have w := z.sub e
    rw [show u-d-(t-d)=u-t by omega] at w
    exact w

def direct (t : Int) (v : D.Raw) := ∃ j, D.hitY t j ∧ j.1=v

def jump (r : Int) (v : D.Raw) :=
  ∃ i j, Carry.Close D.Y.order r (D.Y.addr j-D.Y.addr i) 0 ∧ j.1=v

theorem direct_one (t : Int) : Mix.Small (D.direct t) 1 := by
  apply Mix.Small.unique
  rintro u v ⟨i,g,rfl⟩ ⟨j,h,rfl⟩
  rw [D.exactY g h]

theorem matchY {i j : D.Mark} (first : D.hitY (t-r) i)
    (second : D.hitY t j) : D.jump r j.1 := by
  have e := second.sub first
  rw [show t-(t-r)=r by omega] at e
  exact ⟨i,j,e,rfl⟩

theorem displaced {i : D.Mark} (hit : D.hitY (t-r) i)
    (any : D.jump r v) (ne : ¬D.direct t v) :
    D.Y.loss t 0 i := by
  obtain ⟨j,l,q,h⟩ := any
  have e := hit.add q
  rw [Int.sub_add_cancel,show D.Y.addr i+(D.Y.addr l-D.Y.addr j)=
      D.Y.addr i+D.Y.addr l-D.Y.addr j by omega] at e
  by_cases eq : i=j
  · subst j
    rw [show D.Y.addr i+D.Y.addr l-D.Y.addr i=D.Y.addr l by omega] at e
    exact False.elim (ne ⟨_,e,h⟩)
  · exact ⟨some l,some j,fun s => eq (Option.some.inj s),e⟩

theorem displacements (t : Int) :
    Mix.Small (fun s => ∃ (i : D.Mark), ∃ r v, i.2=s ∧
      D.hitY (t-r) i ∧ D.jump r v ∧ ¬D.direct t v) 2 := by
  apply ((D.Y.two (r:=0) t D.Y.pos).image Prod.snd).implies
  rintro _ ⟨i,r,v,rfl,hi,q,ne⟩
  exact ⟨_,D.displaced hi q ne,rfl⟩

end Channel

end
end GSH.Beacon
