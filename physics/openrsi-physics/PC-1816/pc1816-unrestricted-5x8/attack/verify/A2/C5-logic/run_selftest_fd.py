#!/usr/bin/env python3
"""Run selftest.fd_check() of the track (Jacobian FD check, region corners, 20,000 random points per m)
without its Pool(8) section (CPU cap)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '../../../state/cores')))
import selftest  # noqa: E402
if __name__ == '__main__':
    selftest.fd_check()
