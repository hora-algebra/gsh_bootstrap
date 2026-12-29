module

public import GSH.Mixed.Tie

@[expose] public section

/-!
The role of prefix disclosure. Instantaneous outputs are forced
on the intersection of all the admitted completion classes. The
pending report at the same location remains unrestricted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Archive
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d}
variable {B : Desk F Q J} {T : Action α M V}
variable {legal : Geom.Tape α M D d → Prop}
variable {G : Archive B T legal}
variable {A : Round (Geom.Symbol α M D d) Q J V}

def paired (share : G.Shared) (test : G.Proof A) (same : A.start=B.init) :
    A.Coupled legal where
  related := G.related
  start := by
    intro y z ok more
    by_cases h : y=z
    · exact .inl ⟨h,rfl⟩
    obtain ⟨m,a,e⟩ := G.cover y ok
    obtain ⟨n,b,f⟩ := G.cover z more
    rw [same]
    exact .inr ⟨m,n,[],h,a,b,e,f,B.begin _,B.begin _⟩
  step := by
    intro x y z i j c input
    rcases input with ⟨eq,rfl⟩|⟨⟨s,a⟩,⟨t,b⟩,p,diff,u,v,e,f,w,r⟩
    · obtain ⟨_,rfl⟩ := List.cons.inj eq
      exact Agreement.same G _ _ _ _
    have pair : G.Both s t a b p (x++[c]) y z i j :=
      ⟨u,v,by rw [List.append_assoc]; exact e,by rw [List.append_assoc]; exact f,
        fun ee => diff (congrArg _ ee),by simp,by simpa,by simpa⟩
    cases h : B.focus ⟨s,a⟩ (x++[c]).length with
    | none => exact pair.none share test h
    | some k => obtain ⟨l,r⟩ := k;exact pair.some share test h

theorem tests (share : G.Shared) (test : G.Proof A) (same : A.start=B.init)
    (q : Listed Q) (j : Listed J) (v : Listed V)
    (valid : Observable legal) (steps : ∀ q, Bilateral (A.step q)) :
    (A.query legal).Tests :=
  Round.certified q j v valid steps (paired share test same)

end
end GSH.Mixed.Hot.Archive
