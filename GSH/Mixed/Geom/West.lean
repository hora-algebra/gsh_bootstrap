module

public import GSH.Dispatch.Station
public import GSH.Pilot.Registry
public import GSH.Mixed.Geom.Timeline

@[expose] public section

/-! Short nominal claims use only an arithmetic reading, the
site list, and a vacancy check. The clean terminal interval
will imply that check at the true shifted start. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.West
open GSH.Avoider GSH.Dispatch GSH.Pilot GSH.Mix GSH.Mix.Residues
open scoped Classical
noncomputable section

variable {α M V E I : Type} {T : Action α M V}
    {p : PacketSpec.Param} {K : Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step u e w z : Int} {reg : Registry I num S.F.N}
    {s : GSH.Sites.Scale} {A : GSH.Recall.Line}
    {d d' c i j : Nat} {l m : S.tag}

structure Ready (S : Station K P) (s : GSH.Sites.Scale) (step : Int) : Prop where
  small : S.F.N≤1000*(s.g:Int)
  large : 5*(s.δ:Int)≤step

def Drive (S : Station K P) (reg : Registry I num S.F.N) (step : Int)
    (d : Nat) (l : S.tag) :=
  ∃ u e : Int, S.B.west l u ∧ 0≤e ∧ (d:Int)=u+e*step ∧
    (e≠0 → ∃ h, Guards.Lift reg.book reg.m e h u)

def Names (S : Station K P) (reg : Registry I num S.F.N) (step : Int)
    (s : GSH.Sites.Scale) (A : GSH.Recall.Line) (c j : Nat) (l : S.tag) :=
  A.site j ∧ j<A.bound ∧ j≤c ∧ Drive S reg step (c-j) l ∧
    ∀ i, j+2*s.δ≤i → i≤c → i<A.bound → ¬A.site i

theorem Ready.pos (h : Ready S s step) : 0<step := by
  have := h.large
  have := s.gap
  have := s.large
  have := s.enough
  omega

theorem Ready.length (h : Ready S s step) (arm : S.B.west l u) :
    0<u ∧ u<s.g ∧ u<step := by
  have : S.B.F.N≤1000*(s.g:Int) := h.small
  have := h.large
  have := S.B.leftShort arm.1
  have := s.large
  have := s.enough
  omega

theorem Lift.agree {h k : I} (a : Guards.Lift reg.book reg.m e h u)
    (b : Guards.Lift reg.book reg.m e k w) (pos : 0<u) : u=w := by
  by_cases same : h=k
  · subst k
    exact a.localRead.symm.trans b.localRead
  have := b.foreign h same
  have := a.localRead
  omega

theorem Names.close (a : Names S reg step s A c i l)
    (b : Names S reg step s A c j m) : i<j+2*s.δ :=
  Nat.lt_of_not_ge (fun bad => b.2.2.2.2 i bad a.2.2.1 a.2.1 a.1)

end
end GSH.Mixed.Geom.West
