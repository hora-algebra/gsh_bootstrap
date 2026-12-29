module

public import GSH.Pinning.Separation

@[expose] public section

/-!
The priority comparisons use both unprojected readings. A
candidate preserving these readings is incompatible with a
surviving unequal pair. On an agreement their true values
are verified, including a fine signal superseded by the
coarse priority.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k) {t v : B.F.Tag} {x x' y y' z w : Int}

noncomputable def high (z : Int) := B.W.P.A.read (z/P.D)
noncomputable def low (_ : Assembly P A k) (z : Int) := P.Y.signal (z%P.D)
def Same (z w : Int) := B.high z=B.high w ∧ B.low z=B.low w
def marked (z : Int) (t : B.T) :=
  (∃ a, B.high z=some (a,B.G.stamp t)) ∨
  (∃ l i j, (B.recd t).plan=.inl (l,i,j) ∧ B.low z l)

theorem verified (l : B.F.L t x) (g : B.F.R t y) :
    B.high (x+y)=B.G.claim t.1 ∧ B.low (x+y)=P.Y.proposed (P.Y.view (B.recd t.1).plan) := by
  obtain ⟨a,rfl,rfl,u⟩ := l
  obtain ⟨b,e,rfl,v,_⟩ := g
  have both := same.mp e.symm
  obtain ⟨_,h,f⟩ := Coupling.legal u.1.1 v.1 both
  unfold high low
  change B.W.P.A.read (_/B.W.P.D)=_ ∧ P.Y.signal (_%B.W.P.D)=_
  rw [h,f]
  exact ⟨(Coupling.angular u.1.1 v.1 both.1).2.2.1,
    funext (fun l => propext ((Coupling.fine u.1.1 v.1 both).2 l))⟩

theorem equalSignal (l : B.F.L t x) (l' : B.F.L t x') (g : B.F.R t y) :
    B.Same (x+y) (x'+y) := by
  obtain ⟨h,u⟩ := B.verified l g
  obtain ⟨f,v⟩ := B.verified l' g
  exact ⟨h.trans f.symm,u.trans v.symm⟩

theorem crossed (l : B.F.L t x) (g : B.F.R v y)
    (ne : t≠v) (n : Near B.F.N B.F.D x y z) :
    B.marked z v.1 := by
  obtain ⟨a,rfl,rfl,u⟩ := l
  obtain ⟨b,rfl,rfl,v,_⟩ := g
  rw [B.total] at n
  have near := B.W.answer.near (x:=a) (y:=b) n
  by_cases e : a.t=b.t
  · have diff : a.e≠b.e := fun h => ne (same.mpr ⟨e,h⟩)
    obtain ⟨p,i,j,yes,hit⟩ := Coupling.fineMismatch u.1.1 v.1 e diff near.1
    rw [e] at yes
    exact .inr ⟨p,i,j,yes,hit.1⟩
  · have h := Coupling.coarseMismatch u.1.1 v.1 e near.1 near.2
    exact .inl ⟨_,h.2⟩

theorem veto (l : B.F.L t x) (g : B.F.R v y)
    (n : Near B.F.N B.F.D x y z) (candidate : B.Same z w) (no : ¬B.marked w v.1) :
    t=v := by
  apply Classical.byContradiction
  intro ne
  apply no
  unfold marked
  rw [←candidate.1,←candidate.2]
  exact B.crossed l g ne n

theorem fineLoss {Z : Int → Prop} {d : Nat} (bound : Mix.Small Z d) :
    Mix.Small (fun a => ∃ z, Z z ∧ B.low z a) d := by
  have k := bound.bind (r:=B.low)
    (n:=1) (fun z _ => Mix.Small.unique (fun _ _ h v => Scheme.unique _ h v))
  simpa using k

def taken (z : Int) (i : Fin (P.K+1)) :=
  ∃ a b, B.high z=some (a,b) ∧ b.2.1.2.spare=i

theorem spare {Z : Int → Prop} (bound : Mix.Small Z P.K) :
    ∃ i : Fin (P.K+1), ∀ z, Z z → ¬B.taken z i := by
  have single (z : Int) : Mix.Small (B.taken z) 1 := by
    apply Mix.Small.unique
    rintro i j ⟨a,b,e,rfl⟩ ⟨a',b',e',rfl⟩
    cases (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).2
    rfl
  have loss := bound.bind (r:=B.taken) (fun z _ => single z)
  obtain ⟨i,_,live⟩ := loss.avoid (Count.fin_nd (P.K+1)) (by simp)
  exact ⟨i,fun z h v => live ⟨z,h,v⟩⟩

theorem permitted {t : B.T}
    (label : ¬B.taken z (B.recd t).spare)
    (fine : ∀ l a b, (B.recd t).plan=.inl (l,a,b) → ¬B.low z l) :
    ¬B.marked z t := by
  rintro (⟨a,h⟩|⟨l,i,j,h,v⟩)
  · exact label ⟨a,_,h,rfl⟩
  · exact fine l i j h v

end GSH.Pinning.Assembly

