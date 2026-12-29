module

public import GSH.Dispatch.Checkpoint

@[expose] public section

set_option autoImplicit false
namespace GSH.Lanes
open GSH.Recall GSH.Mixed GSH.Mixed.PacketSpec GSH.Dispatch GSH.Beacon
open scoped Classical
noncomputable section

variable {A B : Line} {I : Type} {p : Param} {F : GSH.Control.Book I}
    {P : Path A} {Q : Path B} {U : Tables p} {C : Catalog p}
    {n m i j k l q z r x y base other δ h d : Nat}
    {D : Intervals l} {post : Option Nat}

def shift (C : Catalog p) (base other : Nat) : Catalog p :=
  { C with place := fun a => C.place a+base-other }

theorem clear {t t' : Nat} (eq : t+base=t'+other)
    (far : reach k*δ<t') (good : ¬(shift C base other).loss U δ k t') :
    ¬C.loss U δ k t := by
  rintro ⟨a,skip,act,near,cheap,check⟩
  apply good
  refine ⟨a,skip,act,?_,cheap,?_⟩
  · change distance t' (C.place a+base-other) _
    unfold distance at *
    omega
  intro b ask ignored
  obtain ⟨b₀,b₁,b₂⟩ := ask
  change distance t' (C.place b+base-other) _ at b₁
  exact check b ⟨b₀,by unfold distance at *;omega,b₂⟩ ignored

theorem start (F : GSH.Control.Book I) : ¬F.Lost 0 := by
  rintro ⟨e,i,u,c,v,_⟩
  have := c.early
  have := F.limit.slack
  omega

end
end GSH.Lanes
