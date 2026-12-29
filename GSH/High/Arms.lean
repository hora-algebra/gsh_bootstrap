import GSH.High.Choose

/-!
Two unilateral tests. Neither sees the other tag. A right test
can quantify over the entire class of possible left contexts. All
of the resulting tests are ultimately used on bounded words.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

variable {D : Type} {m : Nat} {T : Action A M V} {j₀ : Family n}

structure Core (T : Action A M V) (D : Type) (n m : Nat) (τ : Int) (k : Nat) where
  J : Book A M V D n m τ k
  Z : Markers A J.toFrame
  Y : Late T Z D
  B : Table T n
  rows : RowsBound T Z m
  seed : D
  ready : Ready B m

namespace Core
variable (K : Core T D n m τ k)

noncomputable def output (f : Line A) (t r : Int) :=
  result K.B (K.J.read t) f (track K.Z f t) r

/-- The affine multiplier in the output is the actual word product. -/
theorem true_product (endAt : (K.J.lev n).M ≤ r) :
    (K.output f t r).prefixProduct=block T f 0 r := by
  unfold output result
  rw [signal_stamp]
  exact stamp_exact T (spec K.Z f t) endAt

theorem final_data (endAt : (K.J.lev n).M ≤ r) (same : Same 0 r f h) :
    K.output f t r=K.output h t r := by
  obtain ⟨p,q⟩ := visible_data T (spec K.Z f t) (spec K.Z h t) endAt same
  unfold output result
  rw [p,q]

def leftTag (j : K.J.Tag) (x : Int) (l : Word A) :=
  K.J.Left (K.J.info j).2.tail j x ∧
  Verify K.Y (K.J.info j).1 (K.J.info j).2 (K.J.cert j) x l

def fullRows (j : K.J.Tag) (h : Line A) (y : Int) :=
  ∀ s r, Possible T K.Z s h y r → (K.J.info j).2.rows.val s r

def rightTag (j : K.J.Tag) (h : Line A) (y : Int) :=
  (∃ v, K.J.Right (K.J.info j).2.tail j y v) ∧ K.fullRows j h y

def answers (j : K.J.Tag) (h : Line A) (y r : Int) (out : Signal M V) :=
  ∃ x f, K.leftTag j x (cut f 0 x) ∧
    Same 0 (30*K.J.N) (shift f x) h ∧ out=K.output f (x+y) (x+r)

theorem crossed {j l : K.J.Tag} {e : Int} (ne : j≠l)
    (west : K.leftTag j x (cut f 0 x)) (east : K.rightTag l h y)
    (same : Same 0 (30*K.J.N) (shift f x) h)
    (low : 0≤t) (high : t<K.J.N) (lo : -10≤e) (hi : e≤10) (eq : t=(x+y+e)%K.J.N) :
    Direct T (K.J.info j).2.claim (K.J.info l).2.claim (K.output f t r) := by
  obtain ⟨v,right⟩ := east.1
  have lab := K.J.cross ne west.1.1 right.1 lo hi low high eq
  apply direct_of_report K.B _ _ _ lab
  have src := spec K.Z f t
  constructor
  · exact (west.2.1 _ _ _ rfl src).1
  · exact east.2 _ _ ⟨x,t,e,f,_,K.J.left west.1.1,lo,hi,eq,src,same,rfl⟩

variable {c : Claim M V} {tail : Bool}

theorem check {j : K.J.Tag}
    (a : Candidate K.Y K.B (K.J.read t) f t w c tail)
    (name : K.J.info j=(a.j,a.E))
    (cert : a.j.late=true → K.J.cert j=a.cert) (p : Word A) :
    Verify K.Y (K.J.info j).1 (K.J.info j).2 (K.J.cert j) x p ↔
    Verify K.Y a.j a.E a.cert x p := by
  rw [name]
  unfold Verify
  exact and_congr_right fun _ =>
    forall_congr' fun e => by dsimp only; rw [cert e]

theorem offer (f : Line A) (low : 0≤t) (high : t<K.J.N)
    (c : Claim M V) (tail : Bool) :
    ∃ j x y v, (K.J.info j).2.claim=c ∧ (K.J.info j).2.tail=tail ∧
    K.J.L j x ∧ K.J.R j y v ∧ x+y=t ∧
    Verify K.Y (K.J.info j).1 (K.J.info j).2 (K.J.cert j) x (cut f 0 x) ∧
    ∀ h, Same 0 (30*K.J.N) (shift f x) h →
      K.fullRows j h y ∧
      ∀ r, 10*K.J.N≤r → r≤25*K.J.N →
      ∀ s, K.answers j h y r s → s=K.output f t (x+r) ∨ Direct T c c s := by
  obtain ⟨a⟩ := chooseCandidate K.Y K.B (K.J.read t) K.rows K.seed K.ready
    (spec K.Z f t) c tail
  obtain ⟨j,x,y,v,name,cert,L,R,total⟩ := K.J.cover t low high a.j a.E a.cert a.short
  have band := K.J.left L
  rw [name] at band
  refine ⟨j,x,y,v,by rw [name];exact a.name,by rw [name];exact a.mode,
    L,R,total,(K.check a name cert _).mpr (a.left x band),?_⟩
  intro h same
  constructor
  · intro s r pos
    rw [name]
    apply a.rows
    refine ⟨x,band,?_⟩
    rw [show t-x=y by omega]
    obtain ⟨l,z,e,g,p,src,lo,hi,eq,scan,word,final⟩ := pos
    exact ⟨l,z,e,g,p,src,lo,hi,eq,scan,
      fun i il ih => (word i il ih).trans (same i il ih).symm,final⟩
  intro r lo hi s ans
  obtain ⟨l,g,hyp,matchG,rfl⟩ := ans
  have src := K.J.left hyp.1.1
  have agree := K.J.agree L R
  have second := K.J.agree hyp.1.1 R
  have code : K.J.read (l+y)=K.J.read t := by
    rw [← total,agree.2.2.1,second.2.2.1]
  have span : EqualCaps K.J.toFrame a.j.h.val t (l+y) x l := by
    intro i a₁ a₂
    have il : (K.J.info j).1.h.val≤i := by rw [name];exact a₁
    have b₁ := agree.2.2.2 i il a₂
    have b₂ := second.2.2.2 i il a₂
    change v i=(x+y)%(K.J.toFrame.lev (i+1)).L-x at b₁
    change v i=(l+y)%(K.J.toFrame.lev (i+1)).L-l at b₂
    unfold cap
    rw [← total]
    omega
  rw [name] at src
  have result := a.safe x l (l+y) g _ r band src (spec K.Z g _)
    ((K.check a name cert _).mp hyp.2) span
    (fun i il ih => (same i il ih).trans (matchG i il ih).symm) lo hi
  unfold output
  rw [code]
  exact result

end Core
end GSH.High

