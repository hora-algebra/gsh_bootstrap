module

public import GSH.Necklaces.Unshifted

@[expose] public section

/-!
Public label projections of a calibrated station. The finite
alphabet is large enough to pick any angular command with
independent lists, group and spare. The deployment builds
each required field at its prescribed stage.
-/
set_option autoImplicit false
namespace GSH.Necklaces
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch GuardBook GuardScale
variable {A M V P R I J H E : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {h : Nat} {B : Before K D J h}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}


structure Equipment (S : Station K G) (D : Beacon.Ports U n) (Q : Int) where
  board : Schema (Name Q A) (Stamp Q) (Out p M V)
  guard : Binding G board
  large : G.B → Option (Stamp Q)
  pack : ∀ c o, ∃ b, guard.params b=c ∧ large b=o
  read : G.J → Header D M V
  write : ∀ a, ∃ b, read b=a
  command : ∀ j, S.name j=(read j).call
  projection : ∀ j, guard.right j=Dispatch.last (read j).call
  small : Q≤G.Q₀

theorem station (B : Header.Ready K D) (w : Data B) (a : Budget) :
    ∃ S : (guarded B w a).TypeOf, S.name=Header.call ∧
      S.X.get=Prod.fst ∘ Prod.snd ∧ S.X.details=Prod.snd ∘ Prod.snd ∧
      S.F.D=B.stride ∧ Nonempty (Equipment S D B.cutoff) := by
  obtain ⟨S,u,g,h,d⟩ := (guarded B w a).make Header.call
  refine ⟨S,u,g,h,d,⟨⟨w,binding B w a,Prod.snd,?_,id,?_,?_,?_,?_⟩⟩⟩
  · exact fun i j => ⟨(i,j),rfl,rfl⟩
  · exact fun i => ⟨i,rfl⟩
  · exact fun i => congrFun u i
  · exact fun _ => rfl
  · exact Int.le_refl _

namespace Equipment
variable (C : Equipment S D Q)

def params (t : S.tag) := C.guard.cmd S.B t.1
def offset (t : S.tag) := C.large (S.B.recd t.1).parameter
def label (t : S.tag) := C.read (S.B.proj t.1)
def info (q : Physical.Info K.n E) := C.read (G.before q.2)
def plain (t : S.tag) := (C.params t).plain

theorem shown (t : S.tag) : C.info (S.F.info t)=C.label t := rfl
theorem names (t : S.tag) : S.read t=(C.label t).call := C.command _
theorem output (t : S.tag) : C.guard.out S.B t.1=Dispatch.last (S.read t) := by
  rw [C.names];exact C.projection _

theorem rich (u : Params (Name Q A) (Stamp Q)) : ∃ b, C.guard.params b=u := by
  obtain ⟨b,a,_⟩ := C.pack u none
  exact ⟨b,a⟩

theorem stored {role : Physical.Role K.n} {b : G.B} {j : G.J} {a : Int}
    {φ : S.B.Draft z role j b a} {req : Pinning.Assembly.Request φ}
    {i : Fin G.copies} {t : S.tag}
    (e : req.Issued i t x y) :
    C.label t=C.read j ∧ C.params t=C.guard.params b ∧ C.offset t=C.large b ∧
      S.B.typeOf t.1=role := by
  have link := C.guard.issued S.B e
  have proj : S.B.proj t.1=j :=
    (congrArg G.before (congrArg Prod.snd e.1.1)).trans req.early
  exact ⟨congrArg C.read proj,link.1,congrArg C.large e.2.2.1,link.2.2⟩

end Equipment
end
end GSH.Necklaces

