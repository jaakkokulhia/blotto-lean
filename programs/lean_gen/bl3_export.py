import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blotto7_bl3 as b
b.export(3, 49, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bl3_k3.json'))
