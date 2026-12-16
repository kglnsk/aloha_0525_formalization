import Rows00
import Rows01
import Rows02
import Rows03
import Rows04
import Rows05
import Rows06
import Rows07
import Rows08
import Rows09
import Rows10

namespace Aloha.Numeric
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem checked : nodes.all valid = true := by
  simp only [nodes,List.all_cons,List.all_nil,Bool.true_and,
    valid000,valid001,valid002,valid003,valid004,valid005,valid006,valid007,valid008,valid009,
    valid010,valid011,valid012,valid013,valid014,valid015,valid016,valid017,valid018,valid019,
    valid020,valid021,valid022,valid023,valid024,valid025,valid026,valid027,valid028,valid029,
    valid030,valid031,valid032,valid033,valid034,valid035,valid036,valid037,valid038,valid039,
    valid040,valid041,valid042,valid043,valid044,valid045,valid046,valid047,valid048,valid049,
    valid050,valid051,valid052,valid053,valid054,valid055,valid056,valid057,valid058,valid059,
    valid060,valid061,valid062,valid063,valid064,valid065,valid066,valid067,valid068,valid069,
    valid070,valid071,valid072,valid073,valid074,valid075,valid076,valid077,valid078,valid079,
    valid080,valid081,valid082,valid083,valid084,valid085,valid086,valid087,valid088,valid089,
    valid090,valid091,valid092,valid093,valid094,valid095,valid096,valid097,valid098,valid099,
    valid100,valid101,valid102,valid103,valid104,valid105,valid106,valid107,valid108,valid109]

theorem validNode {n : Node} (h : n ∈ nodes) : valid n = true :=
  List.all_eq_true.mp checked n h

#print axioms checked
#print axioms validNode
end Aloha.Numeric
