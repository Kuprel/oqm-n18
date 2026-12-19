import N18.Coupled.Chain

/-! # The edges and knot spacing for interval 4 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def slab4 : Slab where
  c₀ := 226000
  c₁ := 237000
  S₀ := 974143
  S₁ := 971529
  fits := by
    refine ⟨231200/1000000,972906/1000000,?_⟩
    norm_num [side,Edge.Fits,Exact.read,D]

def line4_1 : Line := ⟨6000,131713,⟨0,31640⟩,138124,⟨0,33180⟩,1766⟩

theorem ends4_1 : line4_1.Ends ⟨0,1500⟩ ⟨6000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_1,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_1 : slab4.initial.Joins line4_1.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_1,Slab.initial,slab4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_2 : Line := ⟨10000,139660,⟨0,26033⟩,145417,⟨0,26981⟩,5723⟩

theorem ends4_2 : line4_2.Ends ⟨0,2500⟩ ⟨10000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_2,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_2 : line4_1.strand.Joins line4_2.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_2,line4_1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_3 : Line := ⟨22000,153690,⟨0,21908⟩,159225,⟨0,22976⟩,9168⟩

theorem ends4_3 : line4_3.Ends ⟨0,5500⟩ ⟨22000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_3,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_3 : line4_2.strand.Joins line4_3.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_3,line4_2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_4 : Line := ⟨50000,171191,⟨0,14663⟩,176855,⟨0,16232⟩,17247⟩

theorem ends4_4 : line4_4.Ends ⟨0,12500⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_4,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_4 : line4_3.strand.Joins line4_4.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_4,line4_3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_5 : Line := ⟨80000,194820,⟨5710,0⟩,199274,⟨3299,0⟩,19185⟩

theorem ends4_5 : line4_5.Ends ⟨0,20000⟩ ⟨80000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_5,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_5 : line4_4.strand.Joins line4_5.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_5,line4_4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_6 : Line := ⟨115000,223073,⟨24855,0⟩,229303,⟨25219,0⟩,24572⟩

theorem ends4_6 : line4_6.Ends ⟨0,28750⟩ ⟨115000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_6,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_6 : line4_5.strand.Joins line4_6.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_6,line4_5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_7 : Line := ⟨155000,276404,⟨34125,0⟩,279653,⟨34837,0⟩,25623⟩

theorem ends4_7 : line4_7.Ends ⟨0,38750⟩ ⟨155000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_7,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_7 : line4_6.strand.Joins line4_7.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_7,line4_6,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_8 : Line := ⟨200000,323292,⟨45443,0⟩,326733,⟨46153,0⟩,26021⟩

theorem ends4_8 : line4_8.Ends ⟨0,50000⟩ ⟨200000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_8,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_8 : line4_7.strand.Joins line4_8.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_8,line4_7,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_9 : Line := ⟨245000,385655,⟨48685,0⟩,388582,⟨50808,0⟩,26728⟩

theorem ends4_9 : line4_9.Ends ⟨0,61250⟩ ⟨188750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_9,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_9 : line4_8.strand.Joins line4_9.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_9,line4_8,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_10 : Line := ⟨290000,436192,⟨51271,0⟩,439699,⟨53883,0⟩,20979⟩

theorem ends4_10 : line4_10.Ends ⟨0,72500⟩ ⟨177500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_10,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_10 : line4_9.strand.Joins line4_10.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_10,line4_9,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_11 : Line := ⟨330000,477807,⟨49442,0⟩,481558,⟨52533,0⟩,20609⟩

theorem ends4_11 : line4_11.Ends ⟨0,82500⟩ ⟨167500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_11,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_11 : line4_10.strand.Joins line4_11.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_11,line4_10,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_12 : Line := ⟨370000,512455,⟨33305,0⟩,525809,⟨36422,0⟩,23729⟩

theorem ends4_12 : line4_12.Ends ⟨0,92500⟩ ⟨157500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_12,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_12 : line4_11.strand.Joins line4_12.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_12,line4_11,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_13 : Line := ⟨415000,552217,⟨2429,0⟩,559211,⟨18772,0⟩,22824⟩

theorem ends4_13 : line4_13.Ends ⟨0,103750⟩ ⟨146250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_13,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_13 : line4_12.strand.Joins line4_13.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_13,line4_12,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_14 : Line := ⟨465000,589562,⟨0,16858⟩,596108,⟨0,2142⟩,23483⟩

theorem ends4_14 : line4_14.Ends ⟨0,116250⟩ ⟨133750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_14,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_14 : line4_13.strand.Joins line4_14.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_14,line4_13,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_15 : Line := ⟨520000,628962,⟨0,33520⟩,634978,⟨0,20517⟩,25473⟩

theorem ends4_15 : line4_15.Ends ⟨0,130000⟩ ⟨120000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_15,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_15 : line4_14.strand.Joins line4_15.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_15,line4_14,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_16 : Line := ⟨585000,672831,⟨0,46004⟩,680137,⟨0,37978⟩,31669⟩

theorem ends4_16 : line4_16.Ends ⟨0,146250⟩ ⟨103750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_16,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_16 : line4_15.strand.Joins line4_16.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_16,line4_15,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_17 : Line := ⟨680000,724962,⟨0,45682⟩,737022,⟨0,45620⟩,43234⟩

theorem ends4_17 : line4_17.Ends ⟨0,170000⟩ ⟨80000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_17,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_17 : line4_16.strand.Joins line4_17.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_17,line4_16,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_18 : Line := ⟨800000,784902,⟨0,34419⟩,795706,⟨0,34023⟩,41456⟩

theorem ends4_18 : line4_18.Ends ⟨0,200000⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_18,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_18 : line4_17.strand.Joins line4_18.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_18,line4_17,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_19 : Line := ⟨885000,841740,⟨0,20712⟩,846691,⟨0,20285⟩,36509⟩

theorem ends4_19 : line4_19.Ends ⟨0,115000⟩ ⟨28750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_19,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_19 : line4_18.strand.Joins line4_19.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_19,line4_18,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_20 : Line := ⟨940000,902419,⟨0,12178⟩,904199,⟨0,11930⟩,25752⟩

theorem ends4_20 : line4_20.Ends ⟨0,60000⟩ ⟨15000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_20,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_20 : line4_19.strand.Joins line4_20.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_20,line4_19,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_21 : Line := ⟨974000,947561,⟨0,1490⟩,948833,⟨0,1101⟩,18272⟩

theorem ends4_21 : line4_21.Ends ⟨0,26000⟩ ⟨6500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_21,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_21 : line4_20.strand.Joins line4_21.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_21,line4_20,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line4_22 : Line := ⟨992000,977074,⟨2,0⟩,976349,⟨0,0⟩,5843⟩

theorem ends4_22 : line4_22.Ends ⟨0,8000⟩ ⟨2000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line4_22,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins4_22 : line4_21.strand.Joins line4_22.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line4_22,line4_21,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

end
end N18.Coupled
