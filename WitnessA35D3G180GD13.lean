import AesSboxSlp

/-!
# WitnessA35D3G180GD13: Kernel-Verified Forward AES S-Box SLP (A=35, AD=3, G=180, GD=13)

Forward AES S-box (A=35, AD=3, G=180, GD=13, XX=145): strictly dominates NIST usnistgov/Circuits (commit 12030e3) aes-sbox-a35-ad3-g183-gd13 by 3 gates at GD=13.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 35
- `AND depth (AD)`  = 3
- `#Gates (G)`      = 180 (35 AND + 105 XOR + 40 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 13
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA35D3G180GD13

open AesSboxMc AesSboxSlp

def aesSbox_a35_ad3_g180_gd13 : SlpCircuit where
  gates := [
    ⟨.xor ,   5,   6⟩, -- w8: t1
    ⟨.xor ,   4,   7⟩, -- w9: t2
    ⟨.xnor,   8,   0⟩, -- w10: t3
    ⟨.and ,   9,   8⟩, -- w11: a1
    ⟨.xor ,   1,   2⟩, -- w12: t4
    ⟨.xor ,   6,   7⟩, -- w13: t5
    ⟨.xnor,   3,   6⟩, -- w14: t6
    ⟨.xor ,   1,   4⟩, -- w15: t7
    ⟨.xor ,   1,   5⟩, -- w16: t8
    ⟨.xor ,   3,   4⟩, -- w17: t9
    ⟨.xor ,   0,   3⟩, -- w18: t10
    ⟨.xor ,   2,   7⟩, -- w19: t11
    ⟨.xnor,   0,   6⟩, -- w20: t12
    ⟨.xor ,   0,   1⟩, -- w21: t13
    ⟨.xnor,   3,   8⟩, -- w22: t14
    ⟨.xnor,  13,  12⟩, -- w23: t15
    ⟨.xnor,  21,  19⟩, -- w24: t16
    ⟨.xnor,  24,   8⟩, -- w25: t17
    ⟨.xnor,  22,  12⟩, -- w26: t18
    ⟨.xor ,  15,   8⟩, -- w27: t19
    ⟨.xor ,  16,  13⟩, -- w28: t20
    ⟨.xor ,  17,   2⟩, -- w29: t21
    ⟨.xor ,  20,  17⟩, -- w30: t22
    ⟨.xnor,  14,   2⟩, -- w31: t23
    ⟨.xor ,  19,  14⟩, -- w32: t24
    ⟨.xor ,  22,  15⟩, -- w33: t25
    ⟨.xor ,  13,  15⟩, -- w34: t26
    ⟨.xnor,  18,   8⟩, -- w35: t27
    ⟨.xor ,  23,  14⟩, -- w36: t28
    ⟨.xor ,  18,  11⟩, -- w37: t29
    ⟨.and ,  14,  15⟩, -- w38: a2
    ⟨.and ,  20,   7⟩, -- w39: a3
    ⟨.xor ,  11,  38⟩, -- w40: t30
    ⟨.and ,  34,  22⟩, -- w41: a4
    ⟨.xnor,  22,  40⟩, -- w42: t31
    ⟨.and ,  25,  33⟩, -- w43: a5
    ⟨.and ,  24,  31⟩, -- w44: a6
    ⟨.and ,  29,   5⟩, -- w45: a7
    ⟨.and ,  23,  30⟩, -- w46: a8
    ⟨.and ,  10,  18⟩, -- w47: a9
    ⟨.and ,  35,  32⟩, -- w48: a10
    ⟨.xor ,   0,  12⟩, -- w49: t32
    ⟨.xor ,  44,  46⟩, -- w50: t33
    ⟨.xor ,  50,  42⟩, -- w51: t34
    ⟨.xor ,  49,  51⟩, -- w52: t35
    ⟨.xor ,  26,  45⟩, -- w53: t36
    ⟨.xor ,  12,  46⟩, -- w54: t37
    ⟨.xor ,  47,  48⟩, -- w55: t38
    ⟨.xnor,  20,  40⟩, -- w56: t39
    ⟨.xor ,  16,  39⟩, -- w57: t40
    ⟨.xor ,  43,  48⟩, -- w58: t41
    ⟨.xor ,  38,  39⟩, -- w59: t42
    ⟨.xor ,  59,   4⟩, -- w60: t43
    ⟨.xor ,  59,  29⟩, -- w61: t44
    ⟨.xor ,  59,  36⟩, -- w62: t45
    ⟨.xor ,  41,  47⟩, -- w63: t46
    ⟨.xor ,  53,  63⟩, -- w64: t47
    ⟨.xor ,   0,  41⟩, -- w65: t48
    ⟨.xor ,  65,  19⟩, -- w66: t49
    ⟨.xnor,  56,  50⟩, -- w67: t50
    ⟨.xor ,  67,  27⟩, -- w68: t51
    ⟨.xnor,  67,  33⟩, -- w69: t52
    ⟨.xnor,  67,  36⟩, -- w70: t53
    ⟨.xor ,   2,   6⟩, -- w71: t54
    ⟨.xnor,  71,  18⟩, -- w72: t55
    ⟨.xnor,  71,  22⟩, -- w73: t56
    ⟨.xor ,  25,  71⟩, -- w74: t57
    ⟨.and ,  28,  72⟩, -- w75: a11
    ⟨.xor ,  44,  75⟩, -- w76: t58
    ⟨.xor ,  11,  75⟩, -- w77: t59
    ⟨.xor ,  61,  76⟩, -- w78: t60
    ⟨.xor ,  76,  60⟩, -- w79: t61
    ⟨.xor ,  79,  15⟩, -- w80: t62
    ⟨.xor ,  79,  33⟩, -- w81: t63
    ⟨.xnor,  78,  17⟩, -- w82: t64
    ⟨.xor ,  55,  76⟩, -- w83: t65
    ⟨.xor ,  37,  83⟩, -- w84: t66
    ⟨.xor ,  77,  53⟩, -- w85: t67
    ⟨.xnor,  66,  85⟩, -- w86: t68
    ⟨.xor ,  85,  43⟩, -- w87: t69
    ⟨.xor ,  76,  62⟩, -- w88: t70
    ⟨.xnor,  88,   2⟩, -- w89: t71
    ⟨.xor ,  35,  88⟩, -- w90: t72
    ⟨.xnor,  90,  71⟩, -- w91: t73
    ⟨.and ,  86,  91⟩, -- w92: a12
    ⟨.xor ,  54,  83⟩, -- w93: t74
    ⟨.and ,  51,  78⟩, -- w94: a13
    ⟨.and ,  67,  88⟩, -- w95: a14
    ⟨.xor ,  95,  87⟩, -- w96: t75
    ⟨.and ,  90,  70⟩, -- w97: a15
    ⟨.and ,  82,  52⟩, -- w98: a16
    ⟨.xor ,  98,  96⟩, -- w99: t76
    ⟨.xor ,  60,  64⟩, -- w100: t77
    ⟨.xor ,  46,  57⟩, -- w101: t78
    ⟨.xor ,  32,  33⟩, -- w102: t79
    ⟨.xor , 101,  77⟩, -- w103: t80
    ⟨.xor ,  21,  87⟩, -- w104: t81
    ⟨.xnor, 103, 102⟩, -- w105: t82
    ⟨.xor ,  21, 100⟩, -- w106: t83
    ⟨.xor , 106,  96⟩, -- w107: t84
    ⟨.xor , 100,  13⟩, -- w108: t85
    ⟨.xor ,  88, 102⟩, -- w109: t86
    ⟨.xor , 100,  87⟩, -- w110: t87
    ⟨.xor , 110,  73⟩, -- w111: t88
    ⟨.xor , 101,  74⟩, -- w112: t89
    ⟨.xnor, 112,  58⟩, -- w113: t90
    ⟨.and ,  68, 113⟩, -- w114: a17
    ⟨.xnor,  86, 113⟩, -- w115: t91
    ⟨.xnor, 114,  86⟩, -- w116: t92
    ⟨.and ,  69, 109⟩, -- w117: a18
    ⟨.xor , 116,  92⟩, -- w118: t93
    ⟨.xnor, 103,   5⟩, -- w119: t94
    ⟨.xnor, 105,   2⟩, -- w120: t95
    ⟨.xor , 103,  28⟩, -- w121: t96
    ⟨.and ,  89, 119⟩, -- w122: a19
    ⟨.and , 115, 120⟩, -- w123: a20
    ⟨.and ,  79, 103⟩, -- w124: a21
    ⟨.and , 121,  80⟩, -- w125: a22
    ⟨.and , 105,  81⟩, -- w126: a23
    ⟨.xor ,  94, 124⟩, -- w127: t97
    ⟨.xor , 127, 126⟩, -- w128: t98
    ⟨.xor ,  21, 127⟩, -- w129: t99
    ⟨.xor , 108, 125⟩, -- w130: t100
    ⟨.xor , 130, 128⟩, -- w131: t101
    ⟨.xor ,  95, 126⟩, -- w132: t102
    ⟨.xor , 132, 110⟩, -- w133: t103
    ⟨.xor , 117, 122⟩, -- w134: t104
    ⟨.xnor, 116, 123⟩, -- w135: t105
    ⟨.xor , 134, 111⟩, -- w136: t106
    ⟨.and , 135, 136⟩, -- w137: a24
    ⟨.and , 135, 131⟩, -- w138: a25
    ⟨.and , 118, 133⟩, -- w139: a26
    ⟨.xnor,  93, 119⟩, -- w140: t107
    ⟨.xor , 140, 104⟩, -- w141: t108
    ⟨.xor , 132, 141⟩, -- w142: t109
    ⟨.xor , 128, 107⟩, -- w143: t110
    ⟨.xor , 137, 139⟩, -- w144: t111
    ⟨.xor , 122, 125⟩, -- w145: t112
    ⟨.xor ,  84, 124⟩, -- w146: t113
    ⟨.xnor,  92, 123⟩, -- w147: t114
    ⟨.xor ,  97, 125⟩, -- w148: t115
    ⟨.xor , 148, 134⟩, -- w149: t116
    ⟨.xnor, 149, 129⟩, -- w150: t117
    ⟨.xor , 148, 111⟩, -- w151: t118
    ⟨.xor ,  93, 124⟩, -- w152: t119
    ⟨.xor , 122, 152⟩, -- w153: t120
    ⟨.xnor, 153, 148⟩, -- w154: t121
    ⟨.and , 135, 150⟩, -- w155: a27
    ⟨.xor , 126, 146⟩, -- w156: t122
    ⟨.xnor, 134, 156⟩, -- w157: t123
    ⟨.and , 118, 157⟩, -- w158: a28
    ⟨.xor , 154, 157⟩, -- w159: t124
    ⟨.and , 147, 154⟩, -- w160: a29
    ⟨.and , 135, 159⟩, -- w161: a30
    ⟨.xor , 142, 149⟩, -- w162: t125
    ⟨.xor , 142, 151⟩, -- w163: t126
    ⟨.xnor, 143, 149⟩, -- w164: t127
    ⟨.and , 147, 164⟩, -- w165: a31
    ⟨.and , 147, 163⟩, -- w166: a32
    ⟨.and , 118, 162⟩, -- w167: a33
    ⟨.xor , 167, 144⟩, -- w168: t128
    ⟨.xnor,  99, 145⟩, -- w169: t129
    ⟨.xor , 131, 169⟩, -- w170: t130
    ⟨.and , 147, 169⟩, -- w171: a34
    ⟨.and , 170, 118⟩, -- w172: a35
    ⟨.xor , 160, 161⟩, -- w173: t131
    ⟨.xor , 138, 171⟩, -- w174: t132
    ⟨.xor , 158, 160⟩, -- w175: t133
    ⟨.xor , 174, 175⟩, -- w176: t134
    ⟨.xor , 171, 175⟩, -- w177: t135
    ⟨.xor , 177, 172⟩, -- w178: S4
    ⟨.xor , 174, 155⟩, -- w179: t136
    ⟨.xnor, 179, 139⟩, -- w180: S7
    ⟨.xor , 168, 179⟩, -- w181: S3
    ⟨.xnor, 155, 165⟩, -- w182: S6
    ⟨.xor , 137, 166⟩, -- w183: t137
    ⟨.xnor, 183, 182⟩, -- w184: S5
    ⟨.xnor, 173, 183⟩, -- w185: S1
    ⟨.xnor, 176, 182⟩, -- w186: S0
    ⟨.xor , 182, 174⟩ -- w187: S2
  ]
  outs := [186, 185, 187, 181, 178, 184, 182, 180]

theorem aesSbox_a35_ad3_g180_gd13_cert :
    IsAesSboxSlp aesSbox_a35_ad3_g180_gd13 35 3 180 13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesSboxLut_of_evalAll256 aesSbox_a35_ad3_g180_gd13 (by decide +kernel)⟩

theorem aesSbox_a35_ad3_g180_gd13_cert_alg :
    ∀ x : BitVec 8, aesSbox_a35_ad3_g180_gd13.eval x = aesSboxAlg x :=
  aesSbox_a35_ad3_g180_gd13_cert.eq_alg

#print axioms aesSbox_a35_ad3_g180_gd13_cert

end WitnessA35D3G180GD13
