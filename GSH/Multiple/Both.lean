module

public import GSH.Multiple.Width
public import GSH.Stages.Select

@[expose] public section

/-!
Ordinary reader equipped with a second simultaneously prescribed
table. On every agreement the right tape sees both threshold tests.
-/
set_option autoImplicit false
namespace GSH.Multiple
open Count Signals Pack Stages
variable {C D : Type} {k : Nat} {δ : Int}

structure Both (G : Layout C D δ k) where
  second : G.T → Table C G.A.l
  cover : ∀ (a : Data C D G.cyc.m) (g : PropList C G.A.l)
    (p q : Pattern C G.A.l) (js : List G.J), js.length ≤ k →
    ∃ t, G.A.data t=a ∧ G.A.prop t=g ∧ G.A.table t=want p (G.A.bits t) ∧
      second t=want q (G.A.bits t) ∧ (∀ j ∈ js, G.A.bits t j=false)

theorem bools : Listed Bool := ⟨[false,true],fun b => by cases b <;> simp⟩
theorem both_layout (hc : Listed C) (hd : Listed D) (hδ : 0≤δ) (k : Nat) :
    ∃ G : Layout C D δ k, Nonempty (Both G) := by
  obtain ⟨b⟩ := enhanced bools hc (W:=Empty) ⟨[],fun a => nomatch a⟩ hd hδ k true
  refine ⟨b.G,⟨fun t => b.count t false,?_⟩⟩
  intro a g p q js n
  obtain ⟨t,lab,prop,_,h,zeros⟩ := b.cover a (fun _ => g) (fun _ => none)
    (fun w => if w then p else q) js n
  exact ⟨t,lab,(b.prop_main t).symm.trans (congrFun prop true),
    (b.count_main t).symm.trans (h true),h false,zeros⟩

namespace Both
variable {G : Layout C D δ k} (b : Both G)
def verified (t : G.T) (x : G.X) :=
  b.second t=want (Tests.one G t x false) (G.A.bits t)

theorem stable {t : G.T} {x x' y : G.X}
    (l : G.L t x) (v : b.verified t x) (l' : G.L t x') (v' : b.verified t x')
    (r : G.R t y) (w : Bool) :
    Tests.heavy G w (valSum x y)=Tests.heavy G w (valSum x' y) := by
  funext a
  have h (x : G.X) (p : G.L t x) (q : b.verified t x) :
      hits (Tests.pattern G (valSum x y) w) a =
        ((if w then G.A.table t else b.second t) a).val+
        partialHits (Tests.pattern G y w) (G.A.bits t) false a := by
    cases w
    · exact Tests.counts p r false q a
    · exact Tests.counts p r true p.2.2.1 a
  unfold Tests.heavy popular
  rw [h x l v,h x' l' v']

theorem prescribed (z : G.X)
    (h : ∀ j, Digit (G.base.B j) (z j)) (js : List G.I) (len : js.length ≤ k)
    (a : C) (np : ¬ popular (G.pattern z) a) (om : omits (G.read z) a)
    (av : a ∉ js.filterMap G.avoidLab) (v : D) :
    ∃ u x y, G.lab u=a ∧ G.aux u=v ∧ G.L u x ∧ b.verified u x ∧ G.R u y ∧ valSum x y=z ∧
      ∀ j ∈ js, ∀ x', G.L u x' → x' j=x j := by
  obtain ⟨l₀,lo,hi,cl,cr⟩ := G.cyc.full a (z G.first)
  let bb : Fin G.cyc.m.toNat := ⟨l₀.toNat,by omega⟩
  obtain ⟨u,p,c⟩ := propose (popular (G.pattern z)) (G.H z)
  obtain ⟨t,f,pr,tab,other,zeros⟩ :=
    b.cover (a,v,bb,G.read z) u (G.pattern z) (Tests.pattern G z false) (js.filterMap G.bitRequest)
      (Nat.le_trans (List.length_filterMap_le ..) len)
  have lab : G.lab t=a := by rw [Layout.lab,f]
  have data : G.aux t=v := by rw [Layout.aux,f]
  have claim : G.claim t=G.read z := by rw [Layout.claim,f]
  have anchor : G.anchor t=l₀ := by simp only [Layout.anchor,f,bb,Int.toNat_of_nonneg lo]
  obtain ⟨x,y,l,r,eq⟩ := Layout.split t z h
  have yy : y G.first=z G.first-l₀ := by
    have e := congrFun eq G.first
    simp only [valSum,Layout.anchor_known l,anchor] at e
    omega
  have ok := Layout.both l r (by rw [lab,anchor]; exact cl) (by rw [lab,yy]; exact cr)
    (by rw [lab,eq]; exact np) (by rw [claim,lab]; exact om)
    (by rw [eq]; exact tab) (by rw [eq,pr]; exact p)
    (by rw [eq,pr]; exact c) (by rw [eq,claim])
  refine ⟨t,x,y,lab,data,ok.1,?_,ok.2,eq,Layout.fixed l (by rw [lab]; exact av) zeros⟩
  unfold verified
  rw [Tests.from_left ok.2,eq]
  exact other

end Both

theorem both_reader {s : Nat} (hc : Listed C) (hd : Listed D) (k : Nat) (d : Domain s δ) :
    ∃ b : Reader C D k d, Nonempty (Both b.G) := by
  obtain ⟨G,h⟩ := both_layout hc (hd.prod d.points) (Int.le_of_lt d.pos) k
  obtain ⟨n,r,j⟩ := ranked G.A.listed
  obtain ⟨g,v,i,b⟩ := binary_ranked d.points
  exact ⟨⟨G,n,r,j,g,v,i,b⟩,h⟩
end GSH.Multiple
